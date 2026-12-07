import gzip
import html as html_lib
import importlib.util
import json
import mimetypes
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

APP_NAME = "思维导图工作台"
APP_VERSION = "1.0.5"
GITHUB_REPO = "Bluen01/mindmap-workbench"
RELEASE_EXE_NAME = "MindMapWorkbench.exe"
LATEST_DOWNLOAD_URL = f"https://github.com/{GITHUB_REPO}/releases/latest/download/{RELEASE_EXE_NAME}"
FEEDBACK_API_URL = "https://api.bluen01.ccwu.cc/api/feedback"
BUILTIN_MANUAL_ID = "builtin_manual_guide"
BUILTIN_MANUAL_TITLE = "快速上手与操作手册（示意模板）"


def get_resource_path(relative_path: str) -> str:
    """统一封装资源路径：兼容本地源码开发环境与 PyInstaller 打包后的 sys._MEIPASS 临时解压目录。"""
    if getattr(sys, "frozen", False):
        base = getattr(sys, "_MEIPASS", os.path.dirname(sys.executable))
    else:
        base = os.path.dirname(os.path.abspath(__file__))
    return os.path.join(base, relative_path)


if getattr(sys, "frozen", False):
    RESOURCE_DIR = getattr(sys, "_MEIPASS", os.path.dirname(sys.executable))
    DATA_DIR = os.path.dirname(sys.executable)
else:
    RESOURCE_DIR = os.path.dirname(os.path.abspath(__file__))
    DATA_DIR = RESOURCE_DIR

BASE_DIR = DATA_DIR
DEFAULT_STORAGE_DIR = os.path.join(os.path.expanduser("~"), "MindMapWorkbenchData")
LEGACY_SAVES_DIR = os.path.join(DATA_DIR, "saves")
INDEX_FILE = get_resource_path("index.html")
ASSETS_DIR = get_resource_path("assets")

APPDATA_ROOT = os.environ.get("APPDATA") or os.path.expanduser("~")
CONFIG_DIR = os.path.join(APPDATA_ROOT, "MindMapWorkbench")
CONFIG_FILE = os.path.join(CONFIG_DIR, "config.json")
STORAGE_LOCK = threading.Lock()

# 心跳追踪：当页面关闭且超过超时时间无心跳时自动退出后台服务
LAST_HEARTBEAT = time.time()
HAS_CLIENT_CONNECTED = False
SHUTDOWN_EVENT = threading.Event()
HEARTBEAT_TIMEOUT = 15.0


def _load_config() -> dict:
    try:
        if os.path.isfile(CONFIG_FILE):
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                cfg = json.load(f)
            if isinstance(cfg, dict):
                return cfg
    except Exception:
        pass
    return {}


def _save_config(cfg: dict):
    os.makedirs(CONFIG_DIR, exist_ok=True)
    tmp = CONFIG_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    os.replace(tmp, CONFIG_FILE)


def get_storage_dir() -> str:
    cfg = _load_config()
    sdir = (cfg.get("storage_dir") or "").strip()
    if not sdir:
        sdir = DEFAULT_STORAGE_DIR
        cfg["storage_dir"] = sdir
        try:
            _save_config(cfg)
        except Exception:
            pass
    os.makedirs(sdir, exist_ok=True)
    return sdir


def set_storage_dir(new_dir: str) -> str:
    norm = os.path.abspath(new_dir)
    os.makedirs(norm, exist_ok=True)
    cfg = _load_config()
    cfg["storage_dir"] = norm
    cfg["updatedAt"] = int(time.time() * 1000)
    _save_config(cfg)
    return norm


def get_or_create_device_id() -> str:
    cfg = _load_config()
    did = (cfg.get("device_id") or "").strip()
    if not did:
        did = f"mmw_{uuid.uuid4().hex[:12]}"
        cfg["device_id"] = did
        try:
            _save_config(cfg)
        except Exception:
            pass
    return did


def submit_user_feedback(content: str, contact: str = "") -> dict:
    """复用 E:\\摸鱼小工具 后端反馈接口，附带 [思维导图工作台] 来源标识，仅在用户主动点击发送时调用。"""
    clean_content = (content or "").strip()
    clean_contact = (contact or "").strip()
    if not clean_content:
        return {"ok": False, "error": "请填写反馈内容后再提交"}

    final_content = clean_content
    if not final_content.startswith(f"[{APP_NAME}]"):
        final_content = f"[{APP_NAME}] {final_content}"
    if clean_contact and clean_contact not in final_content:
        final_content = f"{final_content}\n联系方式：{clean_contact}"

    did = get_or_create_device_id()
    payload = {
        "did": did,
        "device_id": did,
        "app_name": APP_NAME,
        "app_version": APP_VERSION,
        "app": APP_NAME,
        "source": APP_NAME,
        "content": final_content[:1000],
        "contact": clean_contact[:100],
        "version": APP_VERSION,
        "os": platform.platform(),
    }
    raw_body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(
        FEEDBACK_API_URL,
        data=raw_body,
        headers={
            "User-Agent": f"MindMapWorkbench/{APP_VERSION}",
            "Content-Type": "application/json; charset=utf-8",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            status = getattr(resp, "status", 200)
            resp_text = resp.read().decode("utf-8", errors="ignore")
            try:
                data = json.loads(resp_text)
            except Exception:
                data = {}
            if status == 200 and isinstance(data, dict) and data.get("ok") is True:
                return {"ok": True}
            return {"ok": False, "error": (data.get("error") if isinstance(data, dict) else None) or f"提交失败 ({status})，请稍后重试"}
    except (urllib.error.URLError, socket.timeout, TimeoutError, OSError):
        return {"ok": False, "offline": True, "error": "当前无网络连接，请检查网络后再试"}
    except Exception:
        return {"ok": False, "offline": True, "error": "当前无网络连接，请检查网络后再试"}


# ==================== 打赏收款码探测与手动 GitHub 更新检测/下载 ====================
UPDATE_DL_LOCK = threading.Lock()
UPDATE_DL_STATE = {
    "status": "idle",   # idle | downloading | done | error
    "downloaded": 0,
    "total": 0,
    "percent": 0,
    "savedPath": "",
    "error": "",
}


def find_donate_assets() -> dict:
    """在打包资源目录与程序同级 assets/ 下查找 wechat_pay.* 与 alipay.* 收款码图片。"""
    exts = (".png", ".jpg", ".jpeg", ".webp")
    res = {"wechat": "", "alipay": ""}
    search_dirs = [get_resource_path("assets"), os.path.join(DATA_DIR, "assets")]
    for prefix, key in (("wechat_pay", "wechat"), ("alipay", "alipay")):
        for d in search_dirs:
            if not os.path.isdir(d):
                continue
            for ext in exts:
                fname = f"{prefix}{ext}"
                if os.path.isfile(os.path.join(d, fname)):
                    res[key] = f"/assets/{fname}"
                    break
            if res[key]:
                break
    return res


def _parse_semver(v: str) -> tuple:
    cleaned = re.sub(r"^v", "", (v or "").strip(), flags=re.I)
    parts = [int(x) for x in re.findall(r"\d+", cleaned)[:4]]
    while len(parts) < 3:
        parts.append(0)
    return tuple(parts)


def check_github_release_update() -> dict:
    """仅在用户手动点击「检查更新」时请求 GitHub Releases latest 接口比对版本号。"""
    repo = (GITHUB_REPO or "").strip().strip("/")
    if not repo or "/" not in repo:
        return {"ok": False, "error": "未配置有效的 GitHub 仓库地址"}
    api_url = f"https://api.github.com/repos/{repo}/releases/latest"
    req = urllib.request.Request(
        api_url,
        headers={
            "User-Agent": f"MindMapWorkbench/{APP_VERSION}",
            "Accept": "application/vnd.github+json",
        },
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="ignore"))
        tag = str(data.get("tag_name") or data.get("name") or "").strip()
        latest_ver = re.sub(r"^v", "", tag, flags=re.I) or APP_VERSION
        has_update = _parse_semver(latest_ver) > _parse_semver(APP_VERSION)
        download_url = ""
        asset_name = ""
        for asset in data.get("assets") or []:
            if not isinstance(asset, dict):
                continue
            aname = str(asset.get("name") or "")
            if aname.lower().endswith(".exe"):
                download_url = str(asset.get("browser_download_url") or "")
                asset_name = aname
                break
        return {
            "ok": True,
            "hasUpdate": has_update,
            "currentVersion": APP_VERSION,
            "latestVersion": latest_ver,
            "releaseNotes": str(data.get("body") or "").strip()[:800],
            "downloadUrl": download_url,
            "assetName": asset_name or f"思维导图工作台_v{latest_ver}.exe",
            "htmlUrl": str(data.get("html_url") or f"https://github.com/{repo}/releases"),
        }
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return {"ok": True, "hasUpdate": False, "currentVersion": APP_VERSION, "latestVersion": APP_VERSION, "note": "仓库暂未发布正式 Release，当前已是最新版本"}
        return {"ok": False, "error": f"检查更新失败 (HTTP {e.code})"}
    except (urllib.error.URLError, socket.timeout, TimeoutError, OSError):
        return {"ok": False, "offline": True, "error": "当前无网络连接或无法访问 GitHub，请检查网络后再试"}
    except Exception as e:
        return {"ok": False, "error": f"检查更新失败：{e}"}


def _get_update_temp_exe_path() -> str:
    return os.path.join(tempfile.gettempdir(), "mmw_update_new.exe")


def _get_update_bat_path() -> str:
    return os.path.join(tempfile.gettempdir(), "mmw_install_update.bat")


def cleanup_temp_update_files():
    """启动时自动清理系统临时目录残留的更新安装包与替换脚本。"""
    for p in (_get_update_temp_exe_path(), _get_update_temp_exe_path() + ".downloading", _get_update_bat_path()):
        try:
            if os.path.isfile(p):
                os.remove(p)
        except Exception:
            pass


cleanup_temp_update_files()


def start_update_download(download_url: str, asset_name: str = "") -> dict:
    if not download_url or not re.match(r"^https?://", download_url, re.I):
        return {"ok": False, "error": "无效的下载地址"}
    with UPDATE_DL_LOCK:
        if UPDATE_DL_STATE["status"] == "downloading":
            return {"ok": True, "alreadyRunning": True}
        UPDATE_DL_STATE.update({"status": "downloading", "downloaded": 0, "total": 0, "percent": 0, "savedPath": "", "error": ""})

    # 流式下载至系统临时目录，严禁下载到桌面或程序同级目录造成残留
    target_path = _get_update_temp_exe_path()

    def _worker():
        tmp_path = target_path + ".downloading"
        try:
            req = urllib.request.Request(download_url, headers={"User-Agent": f"MindMapWorkbench/{APP_VERSION}"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                total = int(resp.headers.get("Content-Length") or "0")
                downloaded = 0
                with open(tmp_path, "wb") as f:
                    while True:
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        f.write(chunk)
                        downloaded += len(chunk)
                        pct = int(min(100, (downloaded * 100) / total)) if total > 0 else 0
                        with UPDATE_DL_LOCK:
                            UPDATE_DL_STATE.update({"downloaded": downloaded, "total": total, "percent": pct})
            os.replace(tmp_path, target_path)
            with UPDATE_DL_LOCK:
                UPDATE_DL_STATE.update({"status": "done", "percent": 100, "savedPath": target_path})
        except Exception as e:
            try:
                if os.path.isfile(tmp_path):
                    os.remove(tmp_path)
            except Exception:
                pass
            with UPDATE_DL_LOCK:
                UPDATE_DL_STATE.update({"status": "error", "error": f"下载失败：{e}"})

    threading.Thread(target=_worker, daemon=True).start()
    return {"ok": True}


def install_update_and_restart() -> dict:
    """复用 E:\\摸鱼小工具 的后台批处理无感替换机制：等待旧进程退出 -> 覆盖当前 sys.executable -> 拉起新版 -> 清理临时文件。"""
    if not getattr(sys, "frozen", False):
        return {"ok": False, "error": "当前为源码运行模式，打包为 .exe 后支持一键覆盖替换并重启"}

    temp_exe = _get_update_temp_exe_path()
    if not os.path.isfile(temp_exe) or os.path.getsize(temp_exe) < 1024:
        return {"ok": False, "error": "未找到已下载的新版安装包，请重新下载"}

    exe_path = os.path.abspath(sys.executable)
    bat_path = _get_update_bat_path()
    cur_pid = os.getpid()

    bat_content = (
        "@echo off\r\n"
        "chcp 65001 >nul\r\n"
        "set /a tries=0\r\n"
        ":wait_loop\r\n"
        f'tasklist /FI "PID eq {cur_pid}" 2>nul | find "{cur_pid}" >nul\r\n'
        "if not errorlevel 1 (\r\n"
        "  set /a tries+=1\r\n"
        "  if %tries% LSS 30 (\r\n"
        "    timeout /t 1 /nobreak >nul\r\n"
        "    goto wait_loop\r\n"
        "  )\r\n"
        ")\r\n"
        "timeout /t 1 /nobreak >nul\r\n"
        "set /a cpy=0\r\n"
        ":copy_loop\r\n"
        f'copy /y "{temp_exe}" "{exe_path}" >nul 2>&1\r\n'
        "if errorlevel 1 (\r\n"
        "  set /a cpy+=1\r\n"
        "  if %cpy% LSS 10 (\r\n"
        "    timeout /t 1 /nobreak >nul\r\n"
        "    goto copy_loop\r\n"
        "  )\r\n"
        ")\r\n"
        f'del /f /q "{temp_exe}" >nul 2>&1\r\n'
        "ie4uinit.exe -show >nul 2>&1\r\n"
        "set _MEIPASS=\r\n"
        "set _MEIPASS2=\r\n"
        "set TCL_LIBRARY=\r\n"
        "set TK_LIBRARY=\r\n"
        f'explorer.exe "{exe_path}"\r\n'
        'del /f /q "%~f0"\r\n'
    )
    with open(bat_path, "w", encoding="utf-8") as f:
        f.write(bat_content)

    clean_env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("_MEI") and k not in ("TCL_LIBRARY", "TK_LIBRARY")
    }
    creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    subprocess.Popen(
        ["cmd.exe", "/c", bat_path],
        env=clean_env,
        creationflags=creationflags,
        close_fds=True,
    )

    # 延迟 350ms 退出主进程，确保 HTTP 响应成功送达前端并触发窗口关闭
    def _exit_soon():
        SHUTDOWN_EVENT.set()
        time.sleep(0.35)
        os._exit(0)

    threading.Thread(target=_exit_soon, daemon=True).start()
    return {"ok": True}


def safe_map_id(raw_id: str) -> str:
    s = (raw_id or "").strip()
    if s.startswith("map_"):
        s = s[4:]
    cleaned = re.sub(r"[^a-zA-Z0-9_\-\u4e00-\u9fff]+", "_", s).strip("_")
    return cleaned[:80] or f"{int(time.time() * 1000)}"


def map_file_path(map_id: str, storage_dir: str = None) -> str:
    sdir = storage_dir or get_storage_dir()
    sid = safe_map_id(map_id)
    return os.path.join(sdir, f"map_{sid}.json")


def _build_self_describing_map(data: dict, fallback_id: str) -> dict:
    now_ms = int(time.time() * 1000)
    sid = safe_map_id(data.get("id") or fallback_id)
    title = (data.get("title") or data.get("name") or "未命名思维导图").strip() or "未命名思维导图"
    nodes = data.get("nodes") if isinstance(data.get("nodes"), list) else []
    edges = data.get("edges") if isinstance(data.get("edges"), list) else []
    if not edges and nodes:
        edges = [
            {"from": n["parentId"], "to": n["id"]}
            for n in nodes
            if isinstance(n, dict) and n.get("parentId") and n.get("id")
        ]
    frames = data.get("frames") if isinstance(data.get("frames"), list) else []
    view = data.get("view") if isinstance(data.get("view"), dict) else {"x": 80, "y": 80, "scale": 1}
    theme = data.get("theme") if isinstance(data.get("theme"), dict) else None
    out = {
        "id": sid,
        "title": title,
        "name": title,
        "createdAt": int(data.get("createdAt") or now_ms),
        "updatedAt": int(data.get("updatedAt") or now_ms),
        "nodes": nodes,
        "edges": edges,
        "frames": frames,
        "view": view,
        "thumbnail": data.get("thumbnail") or "",
        "isBuiltin": bool(data.get("isBuiltin") or sid == BUILTIN_MANUAL_ID),
    }
    if theme:
        out["theme"] = theme
    return out


def create_builtin_manual_map() -> dict:
    """生成内置不可删除的操作手册示意模板（含 4 大彩色渐淡分支 + 1 个演示分组画框）。"""
    now_ms = int(time.time() * 1000)
    demo_frame_id = "frm_manual_demo"
    nodes = [
        # 中心根节点
        {
            "id": "root", "parentId": None, "text": "思维导图工作台 · 操作手册",
            "x": 60, "y": 330, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "#1E293B", "customColor": "#1E293B", "inheritColor": False, "fadeRange": 45, "isRoot": True,
        },
        # 分支一：节点与高效编辑（雾霾靛蓝）
        {
            "id": "m_b1", "parentId": "root", "text": "分支一：节点与高效编辑",
            "x": 380, "y": 95, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "#4F6BED", "customColor": "#4F6BED", "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b1_1", "parentId": "m_b1", "text": "双击任意节点编辑文字（自动清空“新节点”占位词）",
            "x": 660, "y": 40, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b1_2", "parentId": "m_b1", "text": "拖拽节点左右连接端口，松开即可拉出子节点并自动连线",
            "x": 660, "y": 95, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b1_3", "parentId": "m_b1", "text": "画布空白处右键可新建独立节点，滚轮缩放、按住空白拖动平移",
            "x": 660, "y": 150, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        # 分支二：Ctrl 框选与批量操作（鼠尾草绿）
        {
            "id": "m_b2", "parentId": "root", "text": "分支二：Ctrl 框选与批量操作",
            "x": 380, "y": 275, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "#2E8B75", "customColor": "#2E8B75", "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b2_1", "parentId": "m_b2", "text": "按住 Ctrl 键 + 鼠标左键拖动，可框选多个节点",
            "x": 660, "y": 225, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b2_2", "parentId": "m_b2", "text": "框选后右键点击任意选中节点，可批量删除或统一对齐",
            "x": 660, "y": 275, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b2_3", "parentId": "m_b2", "text": "误操作随时按 Ctrl + Z 撤回（最多支持 40 步历史回退）",
            "x": 660, "y": 325, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        # 分支三：PS 色彩体系与分组画框（暮山紫灰，已绑定演示画框）
        {
            "id": "m_b3", "parentId": "root", "text": "分支三：PS 色彩体系与分组画框",
            "x": 380, "y": 485, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": demo_frame_id,
            "color": "#7C5CBF", "customColor": "#7C5CBF", "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b3_1", "parentId": "m_b3", "text": "选中节点打开 PS 渐变色板，支持设置“仅改当前”或“子级逐级渐淡继承”",
            "x": 685, "y": 425, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": demo_frame_id,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b3_2", "parentId": "m_b3", "text": "框选多个节点点击“生成画框”，可整体拖拽归类模块（本分支已绑定演示画框）",
            "x": 685, "y": 490, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": demo_frame_id,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b3_3", "parentId": "m_b3", "text": "支持 72 / 150 / 300 PPI 高清 JPG 导出，满足屏幕预览与印刷需求",
            "x": 685, "y": 555, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": demo_frame_id,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        # 分支四：实时自动保存与路径迁移（琥珀驼金）
        {
            "id": "m_b4", "parentId": "root", "text": "分支四：实时自动保存与路径迁移",
            "x": 380, "y": 700, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "#C8822A", "customColor": "#C8822A", "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b4_1", "parentId": "m_b4", "text": "每步操作自动保存至本地文件夹，无需手动点击保存",
            "x": 685, "y": 645, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b4_2", "parentId": "m_b4", "text": "默认存储于 C 盘用户目录，主页底部可查看或更改路径（自动无损迁移旧数据）",
            "x": 685, "y": 700, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
        {
            "id": "m_b4_3", "parentId": "m_b4", "text": "文件夹拷贝至新电脑后，点击“加载已有路径”即可自动识别全部导图",
            "x": 685, "y": 765, "customWidth": 0, "customHeight": 0, "height": 0,
            "collapsed": False, "image": "", "frameId": None,
            "color": "", "customColor": None, "inheritColor": True, "fadeRange": 45,
        },
    ]
    frames = [
        {
            "id": demo_frame_id,
            "title": "演示分组画框（按住标题栏可整体拖动）",
            "x": 350,
            "y": 380,
            "w": 710,
            "h": 240,
            "color": "#8B5CF6",
        }
    ]
    edges = [{"from": n["parentId"], "to": n["id"]} for n in nodes if n.get("parentId")]
    return {
        "id": BUILTIN_MANUAL_ID,
        "title": BUILTIN_MANUAL_TITLE,
        "name": BUILTIN_MANUAL_TITLE,
        "createdAt": now_ms,
        "updatedAt": now_ms,
        "nodes": nodes,
        "edges": edges,
        "frames": frames,
        "view": {"x": 40, "y": 40, "scale": 0.9},
        "theme": {
            "mode": "default",
            "stops": [
                {"id": "gs-0", "pos": 0, "color": "#2E43B8"},
                {"id": "gs-50", "pos": 50, "color": "#6E85F5"},
                {"id": "gs-100", "pos": 100, "color": "#EEF2FF"},
            ],
        },
        "thumbnail": "",
        "isBuiltin": True,
    }


def ensure_builtin_manual_exists(storage_dir: str = None, force_reset: bool = False) -> dict:
    """确保当前存储目录中始终存在官方操作手册示意模板；force_reset=True 时强制还原默认排版。"""
    sdir = storage_dir or get_storage_dir()
    os.makedirs(sdir, exist_ok=True)
    fpath = map_file_path(BUILTIN_MANUAL_ID, sdir)
    if force_reset or not os.path.isfile(fpath):
        doc = create_builtin_manual_map()
        tmp = fpath + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(doc, f, ensure_ascii=False, indent=2)
        os.replace(tmp, fpath)
        return doc
    try:
        with open(fpath, "r", encoding="utf-8") as f:
            existing = json.load(f)
        if not isinstance(existing, dict) or not existing.get("nodes"):
            return ensure_builtin_manual_exists(sdir, force_reset=True)
        existing["isBuiltin"] = True
        return existing
    except Exception:
        return ensure_builtin_manual_exists(sdir, force_reset=True)


def _migrate_legacy_saves_if_needed():
    """首次升级时若默认 MindMapData 为空且旧 saves/ 存在存档，无损复制为 map_<id>.json。"""
    sdir = get_storage_dir()
    if os.path.abspath(sdir) != os.path.abspath(DEFAULT_STORAGE_DIR):
        return
    if not os.path.isdir(LEGACY_SAVES_DIR):
        return
    existing = [f for f in os.listdir(sdir) if f.startswith("map_") and f.endswith(".json")]
    if existing:
        return
    for fname in os.listdir(LEGACY_SAVES_DIR):
        if not fname.endswith(".json"):
            continue
        src = os.path.join(LEGACY_SAVES_DIR, fname)
        if not os.path.isfile(src):
            continue
        try:
            with open(src, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if not isinstance(raw, dict):
                continue
            sid = safe_map_id(raw.get("id") or fname[:-5])
            doc = _build_self_describing_map(raw, sid)
            dst = map_file_path(sid, sdir)
            with open(dst, "w", encoding="utf-8") as f:
                json.dump(doc, f, ensure_ascii=False, indent=2)
        except Exception:
            continue


_migrate_legacy_saves_if_needed()


def list_maps(storage_dir: str = None):
    sdir = storage_dir or get_storage_dir()
    os.makedirs(sdir, exist_ok=True)
    ensure_builtin_manual_exists(sdir, force_reset=False)
    items = []
    for fname in os.listdir(sdir):
        if not (fname.startswith("map_") and fname.endswith(".json")):
            continue
        fpath = os.path.join(sdir, fname)
        if not os.path.isfile(fpath):
            continue
        fallback_id = fname[4:-5]
        try:
            with open(fpath, "r", encoding="utf-8") as f:
                data = json.load(f)
            mid = safe_map_id(data.get("id") or fallback_id)
            title = (data.get("title") or data.get("name") or fallback_id).strip() or "未命名思维导图"
            created_at = int(data.get("createdAt") or int(os.path.getctime(fpath) * 1000))
            updated_at = int(data.get("updatedAt") or int(os.path.getmtime(fpath) * 1000))
            node_count = len(data.get("nodes", [])) if isinstance(data.get("nodes"), list) else 0
            frame_count = len(data.get("frames", [])) if isinstance(data.get("frames"), list) else 0
            thumbnail = data.get("thumbnail") or ""
            is_builtin = bool(data.get("isBuiltin") or mid == BUILTIN_MANUAL_ID)
        except Exception:
            mid = fallback_id
            title = fallback_id
            created_at = int(os.path.getctime(fpath) * 1000)
            updated_at = int(os.path.getmtime(fpath) * 1000)
            node_count = 0
            frame_count = 0
            thumbnail = ""
            is_builtin = mid == BUILTIN_MANUAL_ID
        items.append({
            "id": mid,
            "title": title,
            "name": title,
            "createdAt": created_at,
            "updatedAt": updated_at,
            "nodeCount": node_count,
            "frameCount": frame_count,
            "thumbnail": thumbnail,
            "filename": fname,
            "isBuiltin": is_builtin,
        })
    # 官方手册始终置顶，其余用户导图按最后修改时间倒序排列
    items.sort(key=lambda x: (0 if x["isBuiltin"] else 1, -x["updatedAt"]))
    return items


def pick_folder_dialog(initial_dir: str = "", title: str = "选择思维导图存储文件夹"):
    """弹出 Windows 原生文件夹选择对话框（优先 tkinter，退化 PowerShell FolderBrowserDialog）。"""
    init = initial_dir if (initial_dir and os.path.isdir(initial_dir)) else get_storage_dir()
    try:
        import tkinter as tk
        from tkinter import filedialog
        root = tk.Tk()
        root.withdraw()
        try:
            root.attributes("-topmost", True)
        except Exception:
            pass
        selected = filedialog.askdirectory(initialdir=init, title=title, mustexist=False)
        root.destroy()
        return selected.strip() if selected else ""
    except Exception:
        pass

    # PowerShell Windows Forms 兜底
    try:
        ps_script = (
            "Add-Type -AssemblyName System.Windows.Forms; "
            "$d = New-Object System.Windows.Forms.FolderBrowserDialog; "
            f"$d.Description = '{title}'; "
            f"$d.SelectedPath = '{init.replace(chr(39), chr(39)*2)}'; "
            "$d.ShowNewFolderButton = $true; "
            "if ($d.ShowDialog() -eq 'OK') { [Console]::Write($d.SelectedPath) }"
        )
        creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        res = subprocess.run(
            ["powershell", "-NoProfile", "-STA", "-Command", ps_script],
            capture_output=True,
            text=True,
            timeout=180,
            creationflags=creationflags,
        )
        return (res.stdout or "").strip()
    except Exception:
        return ""


def open_folder_in_explorer(folder_path: str):
    target = os.path.abspath(folder_path)
    os.makedirs(target, exist_ok=True)
    if sys.platform.startswith("win"):
        try:
            os.startfile(target)
            return
        except Exception:
            subprocess.Popen(["explorer", target])
    else:
        webbrowser.open("file://" + target)


def migrate_storage_dir(target_dir: str):
    """将当前存储目录下的全部 map_*.json 无损复制迁移到新目录，校验数量与 JSON 完整性后再切换 config.json。"""
    with STORAGE_LOCK:
        old_dir = os.path.abspath(get_storage_dir())
        new_dir = os.path.abspath((target_dir or "").strip())
        if not new_dir:
            raise ValueError("目标存储路径不能为空")
        if os.path.normcase(old_dir) == os.path.normcase(new_dir):
            return {"storageDir": new_dir, "migratedCount": 0, "maps": list_maps(new_dir)}

        os.makedirs(new_dir, exist_ok=True)
        src_files = [
            f for f in os.listdir(old_dir)
            if f.startswith("map_") and f.endswith(".json") and os.path.isfile(os.path.join(old_dir, f))
        ]

        copied = []
        for fname in src_files:
            src_path = os.path.join(old_dir, fname)
            dst_path = os.path.join(new_dir, fname)
            tmp_path = dst_path + ".migrating"
            shutil.copy2(src_path, tmp_path)
            os.replace(tmp_path, dst_path)
            copied.append((fname, src_path, dst_path))

        # 完整性校验：逐文件核对存在性、字节大小及 JSON 可解析性
        if len(copied) != len(src_files):
            raise RuntimeError("迁移文件数量不一致，已中止切换以保护原数据")
        for fname, src_path, dst_path in copied:
            if not os.path.isfile(dst_path):
                raise RuntimeError(f"校验失败：目标文件缺失 ({fname})")
            if os.path.getsize(src_path) != os.path.getsize(dst_path):
                raise RuntimeError(f"校验失败：文件字节大小不一致 ({fname})")
            with open(dst_path, "r", encoding="utf-8") as f:
                parsed = json.load(f)
            if not isinstance(parsed, dict):
                raise RuntimeError(f"校验失败：JSON 结构损坏 ({fname})")

        # 全部校验通过后再切换 config.json
        set_storage_dir(new_dir)
        return {
            "storageDir": new_dir,
            "oldDir": old_dir,
            "migratedCount": len(copied),
            "maps": list_maps(new_dir),
        }


# ==================== 飞书链接与离线文件三引擎解析器 ====================
DESKTOP_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/128.0.0.0 Safari/537.36 Edg/128.0.0.0"
)


def _clean_node_text(s: str) -> str:
    if not s:
        return ""
    s = html_lib.unescape(str(s))
    s = re.sub(r"[\r\n\t]+", " ", s)
    s = re.sub(r"\s{2,}", " ", s).strip()
    s = re.sub(r"^(?:[•·●○▪▫◆◇▶▸\-*+]+)\s*", "", s).strip()
    return s


def _count_tree_nodes(tree) -> int:
    if not tree or not isinstance(tree, dict):
        return 0
    return 1 + sum(_count_tree_nodes(c) for c in tree.get("children", []))


def _extract_balanced_json(text: str, start_idx: int, max_len: int = 2_500_000):
    if start_idx < 0 or start_idx >= len(text) or text[start_idx] not in "{[":
        return None
    open_ch = text[start_idx]
    close_ch = "}" if open_ch == "{" else "]"
    depth = 0
    in_str = False
    esc = False
    end_limit = min(len(text), start_idx + max_len)
    for i in range(start_idx, end_limit):
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0:
                    return text[start_idx : i + 1]
    return None


def _extract_rich_text_value(val) -> str:
    """提取飞书 mindnotes / docx 的富文本字段（支持 list[{text, style, type}] / dict / str）。"""
    if isinstance(val, str):
        return _clean_node_text(val)
    if isinstance(val, list):
        parts = []
        for item in val:
            if isinstance(item, str):
                parts.append(item)
            elif isinstance(item, dict):
                t = item.get("text")
                if t is None:
                    tr = item.get("text_run") or item.get("textRun")
                    if isinstance(tr, dict):
                        t = tr.get("content") or tr.get("text")
                if t is None:
                    t = item.get("content")
                if t is not None:
                    parts.append(str(t))
        return _clean_node_text("".join(parts))
    if isinstance(val, dict):
        # 飞书 Docx / Mindnote initialAttributedTexts
        iat = val.get("initialAttributedTexts")
        if isinstance(iat, dict):
            tdict = iat.get("text")
            if isinstance(tdict, dict) and tdict:
                joined = "".join(str(v) for v in tdict.values())
                if joined.strip():
                    return _clean_node_text(joined)
        # 飞书 elements[].text_run.content
        elems = val.get("elements")
        if isinstance(elems, list):
            res = _extract_rich_text_value(elems)
            if res:
                return res
        for sub_k in ("text", "content", "plain_text"):
            if val.get(sub_k) is not None:
                res = _extract_rich_text_value(val.get(sub_k))
                if res:
                    return res
    return ""


def _extract_block_text(block: dict) -> str:
    if not isinstance(block, dict):
        return ""
    data = block.get("data") if isinstance(block.get("data"), dict) else block
    main_text = ""
    for key in ("text", "title", "content", "label", "name", "plain_text"):
        if key in data and data.get(key) is not None:
            candidate = _extract_rich_text_value(data.get(key))
            if candidate:
                main_text = candidate
                break
    # 提取飞书思维笔记节点的灰字备注 (note)
    note_text = ""
    for nk in ("note", "notes", "remark", "subtext"):
        if nk in data and data.get(nk) is not None:
            cand_note = _extract_rich_text_value(data.get(nk))
            if cand_note:
                note_text = cand_note
                break
    if note_text:
        if main_text and note_text not in main_text:
            return f"{main_text}（{note_text}）"
        return main_text or note_text
    return main_text


def _parse_feishu_mindnote_nodes(nodes_list, page_title: str):
    """将飞书 collab_client_vars.nodes 递归转换为标准多级树形 JSON（保留括号备注与灰字备注）。"""
    if not isinstance(nodes_list, list) or not nodes_list:
        return None

    def convert(nd, depth: int = 0):
        if depth > 50 or not isinstance(nd, dict):
            return None
        main_text = _extract_rich_text_value(nd.get("text"))
        note_text = _extract_rich_text_value(nd.get("note"))
        if note_text:
            if main_text and note_text not in main_text:
                full_text = f"{main_text}（{note_text}）"
            else:
                full_text = main_text or note_text
        else:
            full_text = main_text

        children = []
        raw_children = nd.get("children")
        if isinstance(raw_children, list):
            for ch in raw_children:
                cnode = convert(ch, depth + 1)
                if cnode:
                    children.append(cnode)

        if not full_text and not children:
            return None
        node_out = {"text": full_text or "未命名节点", "children": children}
        if note_text:
            node_out["note"] = note_text
        return node_out

    top_children = []
    for item in nodes_list:
        conv = convert(item, 0)
        if conv:
            top_children.append(conv)

    if not top_children:
        return None
    if len(top_children) == 1 and (not page_title or top_children[0]["text"] == page_title):
        return top_children[0]
    return {"text": page_title or "飞书思维导图", "children": top_children}


# 飞书隐藏菜单 / 快捷键说明黑名单关键词（用于严格过滤 DOM 兜底误抓）
_SHORTCUT_NOISE_KEYWORDS = (
    "切换完成状态",
    "Ctrl + Enter",
    "Ctrl+Enter",
    "Shift + Tab",
    "Shift+Tab",
    "Alt + Enter",
    "Alt+Enter",
    "Cmd + Enter",
    "⌘ +",
    "快捷键",
    "键盘快捷方式",
    "快捷操作",
    "插入子节点",
    "插入同级节点",
    "进入演示模式",
    "收起/展开所有",
)

_SKIP_CLASS_TOKENS = (
    "shortcut",
    "hotkey",
    "keyboard",
    "help-panel",
    "help-modal",
    "popover",
    "dropdown",
    "context-menu",
    "contextmenu",
    "tooltip",
    "menu-list",
)


def _tree_contains_shortcut_noise(nodes) -> bool:
    """检测整棵候选大纲树是否为飞书快捷键列表/菜单噪声。"""
    hits = 0
    total = 0

    def walk(node):
        nonlocal hits, total
        if not isinstance(node, dict):
            return
        total += 1
        txt = node.get("text") or ""
        if any(kw.lower() in txt.lower() for kw in _SHORTCUT_NOISE_KEYWORDS):
            hits += 1
        for ch in node.get("children", []):
            walk(ch)

    if isinstance(nodes, list):
        for n in nodes:
            walk(n)
    elif isinstance(nodes, dict):
        walk(nodes)

    if hits >= 2:
        return True
    if hits >= 1 and total <= 6:
        return True
    return False


def _tree_from_block_map(block_map: dict, fallback_title: str = "飞书导图"):
    if not isinstance(block_map, dict) or not block_map:
        return None
    # 找到根节点（page / root / 无父级或 children 最多的顶层块）
    child_ids = set()
    for bid, blk in block_map.items():
        if not isinstance(blk, dict):
            continue
        data = blk.get("data") if isinstance(blk.get("data"), dict) else blk
        ch = data.get("children") or blk.get("children") or []
        if isinstance(ch, list):
            for cid in ch:
                if isinstance(cid, str):
                    child_ids.add(cid)

    root_id = None
    for bid, blk in block_map.items():
        if not isinstance(blk, dict):
            continue
        data = blk.get("data") if isinstance(blk.get("data"), dict) else blk
        btype = str(data.get("type") or blk.get("type") or "").lower()
        if btype in ("page", "root", "mind_note", "mindnote", "document"):
            root_id = bid
            break
    if not root_id:
        roots = [bid for bid in block_map.keys() if bid not in child_ids]
        root_id = roots[0] if roots else next(iter(block_map.keys()))

    seen = set()

    def build(bid):
        if bid in seen or bid not in block_map:
            return None
        seen.add(bid)
        blk = block_map[bid]
        if not isinstance(blk, dict):
            return None
        data = blk.get("data") if isinstance(blk.get("data"), dict) else blk
        text = _extract_block_text(blk)
        raw_children = data.get("children") or blk.get("children") or []
        children = []
        if isinstance(raw_children, list):
            for cid in raw_children:
                if isinstance(cid, str):
                    cnode = build(cid)
                    if cnode:
                        children.append(cnode)
                elif isinstance(cid, dict):
                    cnode = _tree_from_nested_obj(cid)
                    if cnode:
                        children.append(cnode)
        if not text and not children:
            return None
        return {"text": text or fallback_title, "children": children}

    tree = build(root_id)
    if tree and _count_tree_nodes(tree) >= 2:
        return tree
    return None


def _tree_from_nested_obj(obj, depth: int = 0):
    if depth > 40 or not isinstance(obj, dict):
        return None
    text = _extract_block_text(obj)
    raw_children = obj.get("children") or obj.get("nodes") or obj.get("items") or []
    children = []
    if isinstance(raw_children, list):
        for ch in raw_children:
            cnode = _tree_from_nested_obj(ch, depth + 1)
            if cnode:
                children.append(cnode)
    if not text and not children:
        return None
    return {"text": text or "未命名节点", "children": children}


def _find_tree_in_json(obj, fallback_title: str, depth: int = 0):
    if depth > 10:
        return None
    if isinstance(obj, dict):
        for key in ("block_map", "blockMap", "recordMap", "nodeMap", "nodes_map"):
            if isinstance(obj.get(key), dict) and len(obj[key]) >= 2:
                t = _tree_from_block_map(obj[key], fallback_title)
                if t and _count_tree_nodes(t) >= 2:
                    return t
        for key in ("mind_note", "mindnote", "mindMap", "mind_map", "root", "tree", "outline"):
            if isinstance(obj.get(key), dict):
                t = _tree_from_nested_obj(obj[key])
                if t and _count_tree_nodes(t) >= 2:
                    return t
        if isinstance(obj.get("children"), list) and len(obj["children"]) >= 1:
            t = _tree_from_nested_obj(obj)
            if t and _count_tree_nodes(t) >= 2:
                return t
        for v in obj.values():
            if isinstance(v, (dict, list)):
                t = _find_tree_in_json(v, fallback_title, depth + 1)
                if t:
                    return t
    elif isinstance(obj, list):
        for item in obj[:20]:
            if isinstance(item, (dict, list)):
                t = _find_tree_in_json(item, fallback_title, depth + 1)
                if t:
                    return t
    return None


class _OutlineHTMLParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.title = ""
        self._in_title = False
        self._skip_stack = []
        self.ul_stack = []
        self.top_lists = []
        self.li_stack = []
        self.heading_items = []
        self._cur_heading = None

    def _should_skip_element(self, tag: str, attrs) -> bool:
        if tag in ("script", "style", "noscript", "svg", "template", "nav", "menu"):
            return True
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        if attr_map.get("aria-hidden", "").lower() == "true":
            return True
        if attr_map.get("hidden") is not None and "hidden" in attr_map:
            return True
        role = attr_map.get("role", "").lower()
        if role in ("menu", "menubar", "menuitem", "tooltip", "dialog", "navigation"):
            return True
        style = attr_map.get("style", "").lower().replace(" ", "")
        if "display:none" in style or "visibility:hidden" in style:
            return True
        cls = attr_map.get("class", "").lower()
        if cls and any(tok in cls for tok in _SKIP_CLASS_TOKENS):
            return True
        return False

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        if self._skip_stack:
            self._skip_stack.append(t)
            return
        if self._should_skip_element(t, attrs):
            self._skip_stack.append(t)
            return
        if t == "title":
            self._in_title = True
        elif t in ("ul", "ol"):
            new_list = []
            if self.li_stack:
                self.li_stack[-1]["children_lists"].append(new_list)
            else:
                self.top_lists.append(new_list)
            self.ul_stack.append(new_list)
        elif t == "li":
            item = {"parts": [], "children_lists": []}
            if self.ul_stack:
                self.ul_stack[-1].append(item)
            self.li_stack.append(item)
        elif t in ("h1", "h2", "h3", "h4", "h5", "h6"):
            self._cur_heading = {"level": int(t[1]), "parts": []}

    def handle_endtag(self, tag):
        t = tag.lower()
        if self._skip_stack:
            if self._skip_stack[-1] == t:
                self._skip_stack.pop()
            elif t in self._skip_stack:
                while self._skip_stack and self._skip_stack[-1] != t:
                    self._skip_stack.pop()
                if self._skip_stack:
                    self._skip_stack.pop()
            return
        if t == "title":
            self._in_title = False
        elif t in ("ul", "ol") and self.ul_stack:
            self.ul_stack.pop()
        elif t == "li" and self.li_stack:
            self.li_stack.pop()
        elif t in ("h1", "h2", "h3", "h4", "h5", "h6") and self._cur_heading:
            txt = _clean_node_text("".join(self._cur_heading["parts"]))
            if txt and not any(kw.lower() in txt.lower() for kw in _SHORTCUT_NOISE_KEYWORDS):
                self.heading_items.append((self._cur_heading["level"], txt))
            self._cur_heading = None

    def handle_data(self, data):
        if self._skip_stack:
            return
        if self._in_title:
            self.title += data
        if self.li_stack:
            self.li_stack[-1]["parts"].append(data)
        if self._cur_heading is not None:
            self._cur_heading["parts"].append(data)

    def to_tree(self, fallback_title="导入导图"):
        root_title = _clean_node_text(re.sub(r"\s*[-–—|]\s*(飞书云文档|飞书|Feishu|Lark).*$", "", self.title)) or fallback_title

        def convert_list(lst):
            res = []
            for it in lst:
                txt = _clean_node_text("".join(it["parts"]))
                if txt and any(kw.lower() in txt.lower() for kw in _SHORTCUT_NOISE_KEYWORDS):
                    continue
                children = []
                for cl in it["children_lists"]:
                    children.extend(convert_list(cl))
                if txt or children:
                    res.append({"text": txt or "节点", "children": children})
            return res

        # 挑选节点最多且不含快捷键菜单噪声的 <ul>/<ol>
        best_children = []
        best_count = 0
        for tl in self.top_lists:
            conv = convert_list(tl)
            if not conv or _tree_contains_shortcut_noise(conv):
                continue
            cnt = sum(_count_tree_nodes(c) for c in conv)
            if cnt > best_count:
                best_count = cnt
                best_children = conv
        if best_count >= 2:
            if len(best_children) == 1:
                return best_children[0]
            return {"text": root_title, "children": best_children}

        # 退化：按 H1-H6 标题层级构建树
        if len(self.heading_items) >= 2:
            root = {"text": root_title, "children": []}
            stack = [(0, root)]
            for lvl, txt in self.heading_items:
                node = {"text": txt, "children": []}
                while len(stack) > 1 and stack[-1][0] >= lvl:
                    stack.pop()
                stack[-1][1]["children"].append(node)
                stack.append((lvl, node))
            return root
        return None


def parse_feishu_html_to_tree(html_text: str, fallback_title: str = "飞书思维导图"):
    if not html_text:
        return None
    m_title = re.search(r"<title[^>]*>(.*?)</title>", html_text, re.I | re.S)
    raw_title = m_title.group(1) if m_title else fallback_title
    page_title = _clean_node_text(re.sub(r"\s*[-–—|]\s*(飞书云文档|飞书|Feishu|Lark).*$", "", raw_title)) or fallback_title
    page_title = _clean_node_text(re.sub(r"\s*[-–—|]\s*(飞书云文档|飞书|Feishu|Lark).*$", "", page_title)) or fallback_title

    # 策略 A1（最高优先级）：提取飞书思维笔记专属 collab_client_vars.nodes 多级树 JSON
    for pat in (r'"collab_client_vars"\s*:\s*(\{)', r'"collabClientVars"\s*:\s*(\{)'):
        for m in re.finditer(pat, html_text):
            brace_idx = m.start(1)
            raw_json = _extract_balanced_json(html_text, brace_idx)
            if not raw_json:
                continue
            try:
                obj = json.loads(raw_json)
            except Exception:
                continue
            if isinstance(obj, dict) and isinstance(obj.get("nodes"), list) and obj["nodes"]:
                tree = _parse_feishu_mindnote_nodes(obj["nodes"], page_title)
                if tree and _count_tree_nodes(tree) >= 2 and not _tree_contains_shortcut_noise(tree):
                    return tree

    # 策略 A2：提取 <script> 中嵌入的其他初始 JSON 状态（window.DATA / clientVars / block_map / mind_note）
    patterns = [
        r"(?:window\.DATA|window\.__INITIAL_STATE__|window\.clientVars|clientVars)\s*=\s*(\{)",
        r'"(?:block_map|blockMap|mind_note|mindnote|mindMap)"\s*:\s*(\{)',
    ]
    for pat in patterns:
        for m in re.finditer(pat, html_text):
            brace_idx = m.start(1)
            raw_json = _extract_balanced_json(html_text, brace_idx)
            if not raw_json:
                continue
            try:
                obj = json.loads(raw_json)
            except Exception:
                continue
            if isinstance(obj, dict) and isinstance(obj.get("nodes"), list) and obj["nodes"]:
                tree = _parse_feishu_mindnote_nodes(obj["nodes"], page_title)
                if tree and _count_tree_nodes(tree) >= 2 and not _tree_contains_shortcut_noise(tree):
                    return tree
            tree = _find_tree_in_json(obj, page_title)
            if tree and _count_tree_nodes(tree) >= 2 and not _tree_contains_shortcut_noise(tree):
                return tree

    # 策略 B：提取 HTML 中的静态大纲 DOM（严格过滤隐藏菜单与快捷键列表）
    parser = _OutlineHTMLParser()
    try:
        parser.feed(html_text)
        tree = parser.to_tree(page_title)
        if tree and _count_tree_nodes(tree) >= 2 and not _tree_contains_shortcut_noise(tree):
            return tree
    except Exception:
        pass
    return None


def parse_opml_or_mm_to_tree(xml_text: str, fallback_title: str = "导入导图"):
    if not xml_text or not xml_text.strip():
        return None
    root_el = ET.fromstring(xml_text.strip().encode("utf-8"))
    tag_low = root_el.tag.lower()

    # OPML 格式 (<opml><body><outline text="..."/></body></opml>)
    if tag_low.endswith("opml"):
        title_el = root_el.find(".//head/title")
        doc_title = _clean_node_text(title_el.text) if (title_el is not None and title_el.text) else fallback_title
        body = root_el.find(".//body")
        if body is None:
            return None

        def walk_outline(el):
            txt = _clean_node_text(el.attrib.get("text") or el.attrib.get("title") or "")
            children = [walk_outline(c) for c in el if c.tag.lower().endswith("outline")]
            children = [c for c in children if c]
            if not txt and not children:
                return None
            return {"text": txt or "节点", "children": children}

        top_nodes = [walk_outline(c) for c in body if c.tag.lower().endswith("outline")]
        top_nodes = [c for c in top_nodes if c]
        if not top_nodes:
            return None
        return top_nodes[0] if len(top_nodes) == 1 else {"text": doc_title, "children": top_nodes}

    # FreeMind / XMind .mm 格式 (<map><node TEXT="..."/></map>)
    if tag_low.endswith("map"):
        first_node = root_el.find("node")
        if first_node is None:
            return None

        def walk_mm(el):
            txt = _clean_node_text(el.attrib.get("TEXT") or el.attrib.get("text") or "")
            children = [walk_mm(c) for c in el if c.tag.lower().endswith("node")]
            children = [c for c in children if c]
            if not txt and not children:
                return None
            return {"text": txt or "节点", "children": children}

        return walk_mm(first_node)

    return None


def fetch_feishu_direct(url: str, cookie: str = ""):
    headers = {
        "User-Agent": DESKTOP_UA,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        "Accept-Encoding": "gzip, identity",
    }
    if cookie and cookie.strip():
        headers["Cookie"] = cookie.strip()

    req = urllib.request.Request(url, headers=headers, method="GET")
    with urllib.request.urlopen(req, timeout=15) as resp:
        final_url = resp.geturl()
        raw = resp.read()
        if (resp.headers.get("Content-Encoding") or "").lower() == "gzip":
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        html_text = raw.decode("utf-8", errors="ignore")
        return final_url, html_text


def try_playwright_feishu(url: str):
    if importlib.util.find_spec("playwright") is None:
        return None
    try:
        from playwright.sync_api import sync_playwright
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            page = browser.new_page(user_agent=DESKTOP_UA)
            page.goto(url, wait_until="networkidle", timeout=20000)
            html_text = page.content()
            browser.close()
        return parse_feishu_html_to_tree(html_text)
    except Exception:
        return None


def open_url_in_system_browser(url: str):
    browser = find_chromium_browser()
    if browser:
        try:
            creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
            subprocess.Popen([browser, url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=creationflags)
            return
        except Exception:
            pass
    webbrowser.open(url)


class MindmapRequestHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        # 静默模式不输出控制台访问日志
        pass

    def _send_json(self, payload, status=200):
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _read_json_body(self):
        length = int(self.headers.get("Content-Length", "0") or "0")
        raw = self.rfile.read(length) if length > 0 else b"{}"
        return json.loads(raw.decode("utf-8"))

    def do_GET(self):
        global LAST_HEARTBEAT, HAS_CLIENT_CONNECTED
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path

        if path in ("/", "/index.html"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            if not os.path.isfile(INDEX_FILE):
                self.send_error(404, "index.html not found")
                return
            with open(INDEX_FILE, "rb") as f:
                content = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(content)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(content)
            return

        if path.startswith("/assets/"):
            rel_name = urllib.parse.unquote(path[len("/assets/"):]).lstrip("/\\")
            if not rel_name or ".." in rel_name:
                self.send_error(404, "Not Found")
                return
            candidate = os.path.abspath(os.path.join(ASSETS_DIR, rel_name))
            assets_abs = os.path.abspath(ASSETS_DIR)
            if not candidate.startswith(assets_abs) or not os.path.isfile(candidate):
                # 兼容源码同级或 exe 同级目录下的 assets 文件夹
                fallback = os.path.abspath(os.path.join(DATA_DIR, "assets", rel_name))
                if fallback.startswith(os.path.abspath(os.path.join(DATA_DIR, "assets"))) and os.path.isfile(fallback):
                    candidate = fallback
                else:
                    self.send_error(404, "Asset not found")
                    return
            ctype, _ = mimetypes.guess_type(candidate)
            with open(candidate, "rb") as f:
                raw_asset = f.read()
            self.send_response(200)
            self.send_header("Content-Type", ctype or "application/octet-stream")
            self.send_header("Content-Length", str(len(raw_asset)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw_asset)
            return

        if path == "/api/app/meta":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            self._send_json({
                "ok": True,
                "name": APP_NAME,
                "version": APP_VERSION,
                "githubRepo": GITHUB_REPO,
                "githubUrl": f"https://github.com/{GITHUB_REPO}",
                "downloadUrl": LATEST_DOWNLOAD_URL,
                "donateAssets": find_donate_assets(),
            })
            return

        if path == "/api/update/progress":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            with UPDATE_DL_LOCK:
                snap = dict(UPDATE_DL_STATE)
            self._send_json({"ok": True, **snap})
            return

        if path in ("/api/maps", "/api/projects"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            maps = list_maps()
            sdir = get_storage_dir()
            self._send_json({"maps": maps, "projects": maps, "storageDir": sdir})
            return

        if path == "/api/storage/info":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            sdir = get_storage_dir()
            maps = list_maps(sdir)
            self._send_json({
                "ok": True,
                "storageDir": sdir,
                "defaultDir": DEFAULT_STORAGE_DIR,
                "configPath": CONFIG_FILE,
                "mapCount": len(maps),
            })
            return

        if path.startswith("/api/maps/") or path.startswith("/api/projects/"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            prefix = "/api/maps/" if path.startswith("/api/maps/") else "/api/projects/"
            pid = urllib.parse.unquote(path[len(prefix):])
            fpath = map_file_path(pid)
            if not os.path.isfile(fpath):
                self._send_json({"error": "Map not found"}, 404)
                return
            try:
                with open(fpath, "r", encoding="utf-8") as f:
                    data = json.load(f)
                self._send_json(_build_self_describing_map(data, pid))
            except Exception as e:
                self._send_json({"error": str(e)}, 500)
            return

        self.send_error(404, "Not Found")

    def do_POST(self):
        global LAST_HEARTBEAT, HAS_CLIENT_CONNECTED
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path

        if path == "/api/heartbeat":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            self._send_json({"ok": True})
            return

        if path == "/api/shutdown":
            self._send_json({"ok": True})
            SHUTDOWN_EVENT.set()
            return

        if path == "/api/feedback":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                content = (body.get("content") or "").strip()
                contact = (body.get("contact") or "").strip()
                res = submit_user_feedback(content, contact)
                LAST_HEARTBEAT = time.time()
                self._send_json(res, 200)
            except Exception:
                self._send_json({"ok": False, "offline": True, "error": "当前无网络连接，请检查网络后再试"}, 200)
            return

        if path == "/api/update/check":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            res = check_github_release_update()
            LAST_HEARTBEAT = time.time()
            self._send_json(res, 200)
            return

        if path == "/api/update/download":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                res = start_update_download(body.get("downloadUrl") or "", body.get("assetName") or "")
                self._send_json(res, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 400)
            return

        if path == "/api/update/install":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                res = install_update_and_restart()
                self._send_json(res, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": f"启动安装脚本失败：{e}"}, 500)
            return

        if path == "/api/clipboard/copy":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                text = str(body.get("text") or "")
                if not text:
                    self._send_json({"ok": False, "error": "剪贴板内容为空"}, 400)
                    return
                ok = copy_text_to_clipboard(text)
                self._send_json({"ok": ok}, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 500)
            return

        if path == "/api/open-url":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                url = str(body.get("url") or "").strip()
                if not (url.startswith("http://") or url.startswith("https://")):
                    self._send_json({"ok": False, "error": "仅支持打开 http/https 链接"}, 400)
                    return
                ok = webbrowser.open(url)
                self._send_json({"ok": bool(ok)}, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 500)
            return

        if path == "/api/storage/open-folder":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                sdir = get_storage_dir()
                open_folder_in_explorer(sdir)
                self._send_json({"ok": True, "storageDir": sdir})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 500)
            return

        if path == "/api/storage/pick-folder":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                title = (body.get("title") or "选择思维导图存储文件夹").strip()
                selected = pick_folder_dialog(get_storage_dir(), title)
                LAST_HEARTBEAT = time.time()
                if not selected:
                    self._send_json({"ok": False, "cancelled": True})
                else:
                    self._send_json({"ok": True, "path": os.path.abspath(selected)})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 500)
            return

        if path == "/api/storage/migrate":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                target_dir = (body.get("targetDir") or "").strip()
                result = migrate_storage_dir(target_dir)
                LAST_HEARTBEAT = time.time()
                self._send_json({"ok": True, **result})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 400)
            return

        if path == "/api/storage/load-existing":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                target_dir = (body.get("targetDir") or "").strip()
                if not target_dir or not os.path.isdir(target_dir):
                    self._send_json({"ok": False, "error": "所选路径不存在或不是有效文件夹"}, 400)
                    return
                with STORAGE_LOCK:
                    norm = set_storage_dir(target_dir)
                    maps = list_maps(norm)
                LAST_HEARTBEAT = time.time()
                self._send_json({"ok": True, "storageDir": norm, "mapCount": len(maps), "maps": maps})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 400)
            return

        if path == "/api/import-feishu":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                url = (body.get("url") or "").strip()
                cookie = (body.get("cookie") or "").strip()
                if not url or not re.match(r"^https?://", url, re.I):
                    self._send_json({"ok": False, "error": "请输入有效的 http/https 飞书链接"}, 400)
                    return

                # 第一引擎：标准库高速直连解析
                login_blocked = False
                try:
                    final_url, html_text = fetch_feishu_direct(url, cookie)
                    if "accounts.feishu.cn" in final_url or "passport.feishu.cn" in final_url or "accounts.larksuite.com" in final_url:
                        login_blocked = True
                    else:
                        tree = parse_feishu_html_to_tree(html_text)
                        if tree and _count_tree_nodes(tree) >= 2:
                            self._send_json({"ok": True, "engine": "direct", "tree": tree, "nodeCount": _count_tree_nodes(tree)})
                            return
                except Exception:
                    pass

                # 第二引擎：检测 playwright 动态渲染，否则调用本机 Edge/Chrome 打开链接引导兜底
                pw_tree = try_playwright_feishu(url)
                if pw_tree and _count_tree_nodes(pw_tree) >= 2:
                    self._send_json({"ok": True, "engine": "playwright", "tree": pw_tree, "nodeCount": _count_tree_nodes(pw_tree)})
                    return

                open_url_in_system_browser(url)
                msg = (
                    "检测到该飞书链接需要登录或由前端动态加密渲染，已自动在您的浏览器中打开该页面。"
                    "请在浏览器登录后按 Ctrl+S 保存网页 (.html) 或导出 .opml/.mm，再点击下方「导入本地文件」即可无损还原；"
                    "或在浏览器的开发者工具中复制 Cookie 填入上方重试。"
                ) if login_blocked else (
                    "直连未提取到静态大纲（飞书动态渲染），已在浏览器中为您打开该链接。"
                    "请在页面加载完成后按 Ctrl+S 保存网页 (.html) 或导出 .opml/.mm，通过下方「导入本地文件」一键还原完整导图。"
                )
                self._send_json({"ok": False, "needBrowserFallback": True, "error": msg}, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 500)
            return

        if path == "/api/import-file":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            try:
                body = self._read_json_body()
                filename = (body.get("filename") or "").strip()
                content = body.get("content") or ""
                base_name = os.path.splitext(os.path.basename(filename))[0] or "导入导图"
                ext = os.path.splitext(filename)[1].lower()
                tree = None
                if ext in (".opml", ".mm", ".xml"):
                    tree = parse_opml_or_mm_to_tree(content, base_name)
                elif ext in (".html", ".htm"):
                    tree = parse_feishu_html_to_tree(content, base_name)
                else:
                    # 尝试自动探测 XML / HTML
                    stripped = content.lstrip()
                    if stripped.startswith("<opml") or stripped.startswith("<?xml") or stripped.startswith("<map"):
                        tree = parse_opml_or_mm_to_tree(content, base_name)
                    else:
                        tree = parse_feishu_html_to_tree(content, base_name)

                if tree and _count_tree_nodes(tree) >= 1:
                    self._send_json({"ok": True, "engine": "file", "tree": tree, "nodeCount": _count_tree_nodes(tree)})
                else:
                    self._send_json({"ok": False, "error": "未能从该文件中识别出有效的大纲层级结构，请确认文件为飞书保存的完整网页(.html)或 .opml/.mm 文件。"}, 200)
            except Exception as e:
                self._send_json({"ok": False, "error": "文件解析失败：" + str(e)}, 400)
            return

        if path == f"/api/maps/{BUILTIN_MANUAL_ID}/reset":
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            with STORAGE_LOCK:
                doc = ensure_builtin_manual_exists(force_reset=True)
            self._send_json({"ok": True, "map": doc})
            return

        if (path.startswith("/api/maps/") or path.startswith("/api/projects/")) and path.endswith("/rename"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            prefix = "/api/maps/" if path.startswith("/api/maps/") else "/api/projects/"
            pid = urllib.parse.unquote(path[len(prefix):-len("/rename")])
            try:
                body = self._read_json_body()
                new_title = (body.get("title") or body.get("name") or "").strip()
                if not new_title:
                    self._send_json({"ok": False, "error": "标题不能为空"}, 400)
                    return
                with STORAGE_LOCK:
                    fpath = map_file_path(pid)
                    if not os.path.isfile(fpath):
                        self._send_json({"ok": False, "error": "导图文件不存在"}, 404)
                        return
                    with open(fpath, "r", encoding="utf-8") as f:
                        data = json.load(f)
                    data["title"] = new_title
                    data["name"] = new_title
                    data["updatedAt"] = int(time.time() * 1000)
                    if isinstance(data.get("nodes"), list):
                        for n in data["nodes"]:
                            if isinstance(n, dict) and (n.get("isRoot") or n.get("id") == "root"):
                                n["text"] = new_title
                                break
                    doc = _build_self_describing_map(data, pid)
                    tmp_path = fpath + ".tmp"
                    with open(tmp_path, "w", encoding="utf-8") as f:
                        json.dump(doc, f, ensure_ascii=False, indent=2)
                    os.replace(tmp_path, fpath)
                self._send_json({"ok": True, "id": doc["id"], "title": doc["title"], "updatedAt": doc["updatedAt"]})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 400)
            return

        if path.startswith("/api/maps/") or path.startswith("/api/projects/"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            prefix = "/api/maps/" if path.startswith("/api/maps/") else "/api/projects/"
            pid = urllib.parse.unquote(path[len(prefix):])
            try:
                data = self._read_json_body()
                with STORAGE_LOCK:
                    safe_id = safe_map_id(pid)
                    data["id"] = safe_id
                    data["updatedAt"] = int(time.time() * 1000)
                    doc = _build_self_describing_map(data, safe_id)
                    fpath = map_file_path(safe_id)
                    os.makedirs(os.path.dirname(fpath), exist_ok=True)
                    tmp_path = fpath + ".tmp"
                    with open(tmp_path, "w", encoding="utf-8") as f:
                        json.dump(doc, f, ensure_ascii=False, indent=2)
                    os.replace(tmp_path, fpath)
                self._send_json({"ok": True, "id": safe_id, "updatedAt": doc["updatedAt"]})
            except Exception as e:
                self._send_json({"ok": False, "error": str(e)}, 400)
            return

        self.send_error(404, "Not Found")

    def do_DELETE(self):
        global LAST_HEARTBEAT, HAS_CLIENT_CONNECTED
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path

        if path.startswith("/api/maps/") or path.startswith("/api/projects/"):
            LAST_HEARTBEAT = time.time()
            HAS_CLIENT_CONNECTED = True
            prefix = "/api/maps/" if path.startswith("/api/maps/") else "/api/projects/"
            pid = urllib.parse.unquote(path[len(prefix):])
            if safe_map_id(pid) == BUILTIN_MANUAL_ID:
                self._send_json({"ok": False, "error": "官方操作手册不可删除"}, 403)
                return
            with STORAGE_LOCK:
                fpath = map_file_path(pid)
                if os.path.isfile(fpath):
                    try:
                        os.remove(fpath)
                    except Exception as e:
                        self._send_json({"error": str(e)}, 500)
                        return
            self._send_json({"ok": True})
            return

        self.send_error(404, "Not Found")


def copy_text_to_clipboard(text: str) -> bool:
    """将文本写入系统剪贴板（Windows 优先使用 Win32 CF_UNICODETEXT，兜底使用 clip.exe）。"""
    if platform.system() == "Windows":
        try:
            import ctypes
            CF_UNICODETEXT = 13
            GMEM_MOVEABLE = 0x0002
            user32 = ctypes.windll.user32
            kernel32 = ctypes.windll.kernel32
            user32.OpenClipboard.argtypes = [ctypes.c_void_p]
            user32.OpenClipboard.restype = ctypes.c_int
            user32.EmptyClipboard.restype = ctypes.c_int
            user32.SetClipboardData.argtypes = [ctypes.c_uint, ctypes.c_void_p]
            user32.SetClipboardData.restype = ctypes.c_void_p
            user32.CloseClipboard.restype = ctypes.c_int
            kernel32.GlobalAlloc.argtypes = [ctypes.c_uint, ctypes.c_size_t]
            kernel32.GlobalAlloc.restype = ctypes.c_void_p
            kernel32.GlobalLock.argtypes = [ctypes.c_void_p]
            kernel32.GlobalLock.restype = ctypes.c_void_p
            kernel32.GlobalUnlock.argtypes = [ctypes.c_void_p]
            kernel32.GlobalUnlock.restype = ctypes.c_int
            kernel32.GlobalFree.argtypes = [ctypes.c_void_p]
            kernel32.GlobalFree.restype = ctypes.c_void_p

            raw = (text + "\0").encode("utf-16-le")
            h_mem = kernel32.GlobalAlloc(GMEM_MOVEABLE, len(raw))
            if h_mem:
                p_mem = kernel32.GlobalLock(h_mem)
                if p_mem:
                    ctypes.memmove(p_mem, raw, len(raw))
                    kernel32.GlobalUnlock(h_mem)
                    if user32.OpenClipboard(None):
                        try:
                            user32.EmptyClipboard()
                            if user32.SetClipboardData(CF_UNICODETEXT, h_mem):
                                return True
                        finally:
                            user32.CloseClipboard()
                kernel32.GlobalFree(h_mem)
        except Exception:
            pass
        try:
            creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
            subprocess.run(
                ["clip"],
                input=text.encode("utf-8"),
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                creationflags=creationflags,
            )
            return True
        except Exception:
            return False
    return False


def find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def find_chromium_browser():
    candidates = [
        shutil.which("msedge"),
        shutil.which("chrome"),
        r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
        os.path.expandvars(r"%LOCALAPPDATA%\Google\Chrome\Application\chrome.exe"),
    ]
    for c in candidates:
        if c and os.path.isfile(c):
            return c
    return None


def launch_desktop_window(url: str):
    browser = find_chromium_browser()
    if browser:
        try:
            creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
            subprocess.Popen(
                [browser, f"--app={url}", "--window-size=1440,900"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                creationflags=creationflags,
            )
            return
        except Exception:
            pass
    webbrowser.open(url)


def heartbeat_watchdog(server: ThreadingHTTPServer):
    start_ts = time.time()
    while not SHUTDOWN_EVENT.is_set():
        time.sleep(1.0)
        now = time.time()
        # 若浏览器已连接且超过超时未收到心跳，自动退出避免僵尸进程
        if HAS_CLIENT_CONNECTED and (now - LAST_HEARTBEAT > HEARTBEAT_TIMEOUT):
            SHUTDOWN_EVENT.set()
            break
        # 若启动 60 秒内从未有客户端连接，也安全退出
        if not HAS_CLIENT_CONNECTED and (now - start_ts > 60.0):
            SHUTDOWN_EVENT.set()
            break
    try:
        server.shutdown()
    except Exception:
        pass


def main():
    port = find_free_port()
    server = ThreadingHTTPServer(("127.0.0.1", port), MindmapRequestHandler)
    url = f"http://127.0.0.1:{port}/"

    watchdog = threading.Thread(target=heartbeat_watchdog, args=(server,), daemon=True)
    watchdog.start()

    threading.Timer(0.25, launch_desktop_window, args=(url,)).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
