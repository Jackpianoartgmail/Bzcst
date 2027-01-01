import ctypes, json, math, os, re, shutil, subprocess, threading, time, wave
import tkinter as tk
from ctypes import wintypes as W
from datetime import datetime
from tkinter import filedialog, messagebox, ttk
try:
    import pyaudiowpatch as pyaudio
except ImportError:
    pyaudio = None
APP = "Quick Recorder"
HERE = os.path.dirname(os.path.abspath(__file__))
CONFIG = os.path.join(os.getenv("APPDATA", HERE), "chrome_recorder.json")
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
IDLE_PRIORITY = getattr(subprocess, "IDLE_PRIORITY_CLASS", 0)
SIZES = {"Smallest": "34", "Balanced": "30", "Sharper": "26"}
BG, CARD, GREY, TEXT, MUTED = "#0f1117", "#1a1d27", "#2b3040", "#eef0f6", "#8d94a8"
RED, BLUE, GREEN, AMBER = "#d93f4c", "#3f6fe0", "#238a5c", "#f5b84b"
BUSY = ("starting", "recording", "stopping", "queued", "processing")
MAX_RECORDINGS = 4            # never more than this many windows being captured at once
SETTLE_SECONDS = 2.0          # gfxcapture locks the window size it starts at, so wait for it to stop changing first
SELECT = "#2f4b7c"            # highlight for pending rows picked with drag-select
try:
    ctypes.windll.shcore.SetProcessDpiAwareness(2)
except (AttributeError, OSError):
    pass
# ---------------- Windows ----------------
user32 = ctypes.WinDLL("user32")
kernel32 = ctypes.WinDLL("kernel32")
dwm = ctypes.WinDLL("dwmapi")
ENUMPROC = ctypes.WINFUNCTYPE(W.BOOL, W.HWND, W.LPARAM)
user32.EnumWindows.argtypes = [ENUMPROC, W.LPARAM]
for fn in (user32.IsWindow, user32.IsWindowVisible, user32.IsIconic, user32.SetForegroundWindow):
    fn.argtypes = [W.HWND]
user32.ShowWindow.argtypes = [W.HWND, ctypes.c_int]
user32.GetAncestor.argtypes, user32.GetAncestor.restype = [W.HWND, W.UINT], W.HWND
user32.GetWindow.argtypes, user32.GetWindow.restype = [W.HWND, W.UINT], W.HWND
user32.GetClassNameW.argtypes = user32.GetWindowTextW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
user32.GetWindowThreadProcessId.argtypes = [W.HWND, ctypes.POINTER(W.DWORD)]
user32.GetWindowRect.argtypes, user32.GetWindowRect.restype = [W.HWND, ctypes.POINTER(W.RECT)], W.BOOL
kernel32.OpenProcess.argtypes, kernel32.OpenProcess.restype = [W.DWORD, W.BOOL, W.DWORD], W.HANDLE
kernel32.QueryFullProcessImageNameW.argtypes = [W.HANDLE, W.DWORD, W.LPWSTR, ctypes.POINTER(W.DWORD)]
kernel32.CloseHandle.argtypes = [W.HANDLE]
class Props(ctypes.Structure):
    _pack_ = 1
    _fields_ = [("flags", W.DWORD), ("dest", W.RECT), ("source", W.RECT),
                ("opacity", W.BYTE), ("visible", W.BOOL), ("client_only", W.BOOL)]
dwm.DwmRegisterThumbnail.argtypes = [W.HWND, W.HWND, ctypes.POINTER(W.HANDLE)]
dwm.DwmUnregisterThumbnail.argtypes = [W.HANDLE]
dwm.DwmUpdateThumbnailProperties.argtypes = [W.HANDLE, ctypes.POINTER(Props)]
dwm.DwmQueryThumbnailSourceSize.argtypes = [W.HANDLE, ctypes.POINTER(W.SIZE)]
def is_chrome(hwnd):
    pid, size = W.DWORD(), W.DWORD(32768)
    user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
    handle = kernel32.OpenProcess(0x1000, False, pid.value)
    if not handle:
        return False
    buf = ctypes.create_unicode_buffer(size.value)
    ok = kernel32.QueryFullProcessImageNameW(handle, 0, buf, ctypes.byref(size))
    kernel32.CloseHandle(handle)
    return bool(ok) and os.path.basename(buf.value).lower() == "chrome.exe"
def chrome_windows():
    found = {}
    @ENUMPROC
    def visit(hwnd, _):
        if user32.IsWindowVisible(hwnd) and not user32.GetWindow(hwnd, 4):
            cls, title = ctypes.create_unicode_buffer(256), ctypes.create_unicode_buffer(1024)
            user32.GetClassNameW(hwnd, cls, 256)
            user32.GetWindowTextW(hwnd, title, 1024)
            name = re.sub(r" [-–—] Google Chrome$", "", title.value).strip()
            if name and cls.value.startswith("Chrome_WidgetWin") and is_chrome(hwnd):
                found[int(hwnd)] = name
        return True
    user32.EnumWindows(visit, 0)
    return found
# ---------------- Sound (everything the PC plays) ----------------
class Audio:
    def __init__(self, path):
        self.path, self.lock, self.written = path, threading.Lock(), 0
        self.pa = pyaudio.PyAudio()
        try:
            dev = self.pa.get_default_wasapi_loopback()
            self.rate, channels = int(dev["defaultSampleRate"]), dev["maxInputChannels"]
            self.width = 2 * channels
            self.wav = wave.open(path, "wb")
            self.wav.setnchannels(channels)
            self.wav.setsampwidth(2)
            self.wav.setframerate(self.rate)
            self.start = time.time()
            self.stream = self.pa.open(format=pyaudio.paInt16, channels=channels, rate=self.rate,
                                       input=True, input_device_index=dev["index"],
                                       stream_callback=self.receive)
        except Exception:
            self.pa.terminate()
            raise
    def pad(self, incoming=0):
        gap = int((time.time() - self.start) * self.rate) - self.written - incoming
        if gap > self.rate // 5:
            self.wav.writeframesraw(bytes(gap * self.width))
            self.written += gap
    def receive(self, data, count, timing, status):
        with self.lock:
            self.pad(count)
            self.wav.writeframesraw(data)
            self.written += count
        return None, pyaudio.paContinue
    def close(self):
        try:
            self.stream.stop_stream()
            self.stream.close()
        finally:
            with self.lock:
                self.pad()
                self.wav.close()
            self.pa.terminate()
# ---------------- One recording / one window ----------------
def button(parent, text, command, color=GREY, pad=10):
    return tk.Button(parent, text=text, command=command, bg=color, fg=TEXT, relief="flat",
                     activebackground=BLUE, activeforeground=TEXT, bd=0, padx=pad, pady=2,
                     font=("Segoe UI", 9, "bold"), cursor="hand2")
class Row:
    """Its bar sits above a live preview, or in the bottom tray when there is none."""
    def __init__(self, app, title, hwnd=None, base=None):
        self.app, self.title, self.hwnd, self.base = app, title, hwnd, base
        self.state, self.shown, self.note = "idle", None, ""
        self.proc = self.audio = self.first = self.stop_time = None
        self.frames = self.bytes = self.percent = 0
        self.seconds = self.offset = 0.0
        self.cancelled = False
        self.stamp = self.tag = ""
        self.selected = False     # picked by drag-select (pending rows only)
        self.auto = False         # waiting to start recording automatically
        self.rect = None          # last window size seen, for settle detection
        self.stable_since = None  # when the current size was first seen
        self.frame = tk.Frame(app.root, bg=CARD)
        self.buttons = tk.Frame(self.frame, bg=CARD)
        self.buttons.pack(side="right", padx=4)
        self.body = body = tk.Frame(self.frame, bg=CARD)
        body.pack(side="left", fill="x", expand=True, padx=6, pady=2)
        self.name = tk.Label(body, bg=CARD, fg=TEXT, anchor="w", width=1, font=("Segoe UI", 9, "bold"))
        self.name.pack(fill="x")
        self.info = tk.Label(body, bg=CARD, fg=MUTED, anchor="w", width=1, font=("Segoe UI", 8))
        self.info.pack(fill="x")
    def path(self, ext):
        return self.base + ext
    def alive(self):
        return bool(self.hwnd and user32.IsWindow(self.hwnd))
    def window_size(self):
        """Current window size (w, h), or None if minimised/gone. Position is ignored:
        moving a window does not change the captured aspect, resizing does."""
        if not self.hwnd or user32.IsIconic(self.hwnd):
            return None
        rect = W.RECT()
        if not user32.GetWindowRect(self.hwnd, ctypes.byref(rect)):
            return None
        return (rect.right - rect.left, rect.bottom - rect.top)
    def settled(self):
        """Update settle tracking; True once the size has held for SETTLE_SECONDS.
        gfxcapture fixes its output canvas to the size it starts at (default
        resize_mode=crop), so starting while Chrome is still at its small square
        opening size would lock that square aspect into the whole video."""
        size = self.window_size()
        if size is None:
            self.rect, self.stable_since = None, None
            return False
        if size != self.rect:
            self.rect, self.stable_since = size, time.time()
            return False
        return time.time() - self.stable_since >= SETTLE_SECONDS
    def is_settled(self):
        """Pure check for display: has the current size held long enough?"""
        size = self.window_size()
        return (size is not None and size == self.rect and self.stable_since is not None
                and time.time() - self.stable_since >= SETTLE_SECONDS)
    def save_meta(self):
        with open(self.path(".raw.json"), "w", encoding="utf-8") as f:
            json.dump({"title": self.title, "offset": self.offset, "seconds": self.seconds}, f)
    def remove_files(self, *extensions):
        for ext in extensions:
            try:
                os.remove(self.path(ext))
            except FileNotFoundError:
                pass
    # recording
    def record(self, auto=False):
        if self.state not in ("idle", "done", "failed") or not self.alive():
            return
        if not auto:
            self.auto = False     # a manual click takes over from automatic retries
        app = self.app
        if app.recording_count() >= MAX_RECORDINGS:
            if auto:
                return            # stays waiting; tried again on the next tick
            return messagebox.showerror(APP, f"{MAX_RECORDINGS} recordings are already running. "
                                             "Stop one before starting another.")
        problem = ""
        if not app.ready:
            problem = app.banner.cget("text")
        elif user32.IsIconic(self.hwnd):
            problem = "Restore the minimised Chrome window first."
        elif app.sound.get() and not pyaudio:
            problem = "For sound, run: python -m pip install PyAudioWPatch"
        if problem:
            if auto:
                return            # e.g. minimised: retried on the next tick
            return messagebox.showerror(APP, problem)
        if auto and not self.settled():
            return            # window still opening/resizing: retried on the next tick
        try:
            folder = app.folder.get()
            os.makedirs(folder, exist_ok=True)
            # The page title is often not set yet when recording starts, so the files are
            # named with the title once recording ends (see name_from_title).
            self.stamp, self.tag = f"{datetime.now():%Y-%m-%d_%H-%M-%S}", f"{self.hwnd:x}"
            self.base = os.path.join(folder, f"{self.stamp}_{self.tag}")
            self.fps = int(app.fps.get())
            self.frames = self.bytes = 0
            self.first = self.stop_time = self.audio = None
            self.note, self.offset, self.seconds = "", 0.0, 0.0
            graph = (f"gfxcapture=hwnd={self.hwnd}:max_framerate={self.fps}:capture_cursor=1,"
                     "hwdownload,format=bgra,crop=trunc(iw/2)*2:trunc(ih/2)*2,format=nv12")
            if app.sound.get():
                self.audio = Audio(self.path(".raw.wav"))
            self.save_meta()
            with open(self.path(".log"), "wb") as log:
                self.proc = subprocess.Popen(
                    [app.ffmpeg.get(), "-hide_banner", "-nostats", "-loglevel", "warning",
                     "-progress", "pipe:1", "-filter_complex", graph, "-fps_mode", "cfr",
                     "-r", str(self.fps), *self.app.encoder("20M"), self.path(".raw.mkv")],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
                    creationflags=NO_WINDOW)
            self.state = "starting"
            self.auto = False
            threading.Thread(target=self.watch, daemon=True).start()
            app.save()
        except Exception as exc:
            if self.audio:
                self.audio.close()
            if auto:
                self.auto, self.note, self.state = False, str(exc), "failed"
                return
            messagebox.showerror(APP, f"Could not start recording:\n{exc}")
    def name_from_title(self):
        """Give the files their final name now that the latest title is known.
        Only called after ffmpeg has exited, so nothing holds the files open."""
        safe = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "", self.title)[:70].strip(" .") or "Chrome"
        old, new = self.base, os.path.join(os.path.dirname(self.base), f"{self.stamp}_{safe}_{self.tag}")
        if new == old:
            return
        exts = (".raw.mkv", ".raw.wav", ".raw.json", ".log")
        moved = []
        try:
            for ext in exts:
                if os.path.isfile(old + ext):
                    os.replace(old + ext, new + ext)
                    moved.append(ext)
        except OSError:
            for ext in moved:    # undo a partial rename so the files stay paired
                os.replace(new + ext, old + ext)
            return
        self.base = new
    def watch(self):
        try:
            for raw in self.proc.stdout:
                key, _, value = raw.decode(errors="ignore").strip().partition("=")
                if key == "frame" and value.isdigit():
                    self.frames = int(value)
                    if self.frames and not self.first:
                        self.first = time.time()
                        if self.state == "starting":
                            self.state = "recording"
                elif key == "total_size" and value.isdigit():
                    self.bytes = int(value)
            self.proc.wait()
            ended = self.stop_time or time.time()
            if self.audio:
                try:
                    self.audio.close()
                except Exception as exc:
                    self.note = f"Sound problem: {exc}"
            if not self.frames:
                self.remove_files(".raw.mkv", ".raw.wav", ".raw.json")
                self.note, self.state = "No video was captured", "failed"
                return
            self.seconds = self.frames / self.fps
            if self.audio:
                self.offset = max(0, ended - self.seconds - self.audio.start)
            self.name_from_title()
            self.save_meta()
            self.state = "ask"
        except Exception as exc:
            self.note, self.state = str(exc), "failed"
    def stop(self):
        if self.state not in ("starting", "recording"):
            return
        self.state, self.stop_time = "stopping", time.time()
        def quit_ffmpeg():
            try:
                self.proc.stdin.write(b"q")
                self.proc.stdin.close()
                self.proc.wait(timeout=8)
            except (OSError, subprocess.TimeoutExpired):
                self.proc.kill()
        threading.Thread(target=quit_ffmpeg, daemon=True).start()
    # keep / discard / hide
    def keep(self):
        self.state, self.note, self.cancelled, self.percent = "queued", "", False, 0
        self.detach()
    def detach(self):
        """Drop the preview; any recording carries on in the tray."""
        if self.hwnd:
            self.app.hidden.add(self.hwnd)
            self.hwnd = None
        self.app.layout()
    def hide(self):
        if self.state == "idle":
            self.app.hidden.add(self.hwnd)
            self.app.remove(self)
            self.app.layout()
        else:
            self.detach()
    def discard(self):
        self.app.delete_rows([self])
    def process(self):
        self.state = "processing"
        cmd = [self.app.ffmpeg.get(), "-hide_banner", "-nostats", "-loglevel", "warning",
               "-y", "-progress", "pipe:1",
               "-hwaccel", "d3d11va", "-i", self.path(".raw.mkv")]
        if os.path.isfile(self.path(".raw.wav")):
            cmd += ["-ss", f"{self.offset:.3f}", "-i", self.path(".raw.wav"),
                    "-map", "0:v", "-map", "1:a", "-c:a", "aac", "-b:a", "128k", "-shortest"]
        rate = {"34": "2500k", "26": "7M"}.get(SIZES.get(self.app.size.get()), "4M")
        cmd += ["-vf", "format=nv12", *self.app.encoder(rate),
                "-movflags", "+faststart", self.path(".part.mp4")]
        try:
            with open(self.path(".log"), "wb") as log:
                self.proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                             stderr=log, creationflags=NO_WINDOW | IDLE_PRIORITY)
        except OSError as exc:
            self.note, self.state = str(exc), "ask"
            return
        threading.Thread(target=self.watch_process, daemon=True).start()
    def watch_process(self):
        try:
            for raw in self.proc.stdout:
                key, _, value = raw.decode(errors="ignore").strip().partition("=")
                if key == "out_time_us" and value.isdigit() and self.seconds:
                    self.percent = min(99, int(int(value) / 10000 / self.seconds))
            if self.proc.wait() != 0 or self.cancelled:
                self.remove_files(".part.mp4")
                self.note = "" if self.cancelled else "Processing failed, original is safe"
                self.state = "ask"
                return
            os.replace(self.path(".part.mp4"), self.path(".mp4"))
            self.note = f"{os.path.getsize(self.path('.mp4')) / 1e6:.1f} MB"
            self.remove_files(".raw.mkv", ".raw.wav", ".raw.json", ".log")
            self.state = "done"
        except Exception as exc:
            self.note, self.state = str(exc), "ask"
    def cancel(self):
        if self.state == "queued":
            self.state = "ask"
        elif self.state == "processing":
            self.cancelled = True
            self.proc.kill()
    # display
    def update(self):
        alive = self.alive()
        if self.state != "ask":
            self.selected = False
        bg = SELECT if self.selected else CARD
        for widget in (self.frame, self.buttons, self.body, self.name, self.info):
            widget.config(bg=bg)
        key = (self.state, alive, bool(self.note))
        if key != self.shown:
            self.shown = key
            for child in self.buttons.winfo_children():
                child.destroy()
            items = []
            if self.state == "idle":
                items = [("●", self.record, RED)]
            elif self.state in ("starting", "recording"):
                items = [("■ Stop", self.stop, GREY)]
            elif self.state == "ask":
                items = [("Preview", lambda: os.startfile(self.path(".raw.mkv")), GREY),
                         ("Keep", self.keep, GREEN), ("Delete", self.discard, RED)]
            elif self.state in ("queued", "processing"):
                items = [("Cancel", self.cancel, GREY)]
            elif self.state == "done":
                items = [("Play", lambda: os.startfile(self.path(".mp4")), GREY)]
            if self.state in ("done", "failed"):
                items.append(("●", self.record, RED) if alive
                             else ("Dismiss", lambda: self.app.remove(self), GREY))
            if self.note and self.state in ("ask", "failed") and os.path.isfile(self.path(".log")):
                items.append(("Log", lambda: os.startfile(self.path(".log")), GREY))
            if alive and self.state in ("idle", "failed"):
                items.append(("✕", self.hide, GREY))
            for text, command, color in items:
                button(self.buttons, text, command, color, 7).pack(side="left", padx=2)
        seconds = int(time.time() - self.first) if self.first else 0
        text, color = {
            "idle": ("Ready", MUTED),
            "starting": ("Starting… (restore the window if this stays)", AMBER),
            "recording": (f"● REC {seconds // 60:02}:{seconds % 60:02}  •  {self.bytes / 1e6:.0f} MB", RED),
            "stopping": ("Stopping…", AMBER),
            "ask": (f"Keep?  {int(self.seconds)} s  {self.note}", AMBER),
            "queued": ("Waiting its turn to process…", MUTED),
            "processing": (f"Compressing… {self.percent}%", AMBER),
            "done": (f"✓ Saved  {self.note}", "#3ecf8e"),
            "failed": (f"Failed: {self.note}", AMBER),
        }[self.state]
        if alive and user32.IsIconic(self.hwnd) and self.state in ("idle", "recording"):
            text, color = "MINIMISED: picture is frozen", AMBER
        elif self.state == "idle" and self.auto and not self.is_settled():
            text, color = "Waiting for window size to settle…", AMBER
        self.name.config(text=self.title)
        self.info.config(text=text, fg=color)
# ---------------- App ----------------
class App:
    def __init__(self, root):
        self.root, self.rows, self.ready, self.closing = root, [], False, False
        self.thumbs, self.cells, self.hidden = {}, [], set()
        try:
            with open(CONFIG, encoding="utf-8") as f:
                cfg = json.load(f)
        except (OSError, ValueError):
            cfg = {}
        local = os.path.join(HERE, "ffmpeg-master-latest-win64-gpl", "bin", "ffmpeg.exe")
        ffmpeg = cfg.get("ffmpeg", "")
        if not os.path.isfile(ffmpeg):
            ffmpeg = local if os.path.isfile(local) else shutil.which("ffmpeg") or ""
        self.ffmpeg = tk.StringVar(value=ffmpeg)
        self.folder = tk.StringVar(value=cfg.get("folder", os.path.join(
            os.path.expanduser("~"), "Videos", "Chrome Recordings")))
        self.fps = tk.StringVar(value=cfg.get("fps", "30"))
        self.size = tk.StringVar(value=cfg.get("size", "Balanced"))
        self.sound = tk.BooleanVar(value=cfg.get("sound", pyaudio is not None))
        self.words = tk.StringVar(value=cfg.get("words", ""))
        root.title(APP)
        root.configure(bg=BG)
        root.geometry("920x1200")
        top = tk.Frame(root, bg=BG)
        top.pack(fill="x", padx=10, pady=(8, 4))
        for text, command in (("Recordings", self.open_folder), ("Change folder", self.choose_folder),
                              ("Locate FFmpeg", self.choose_ffmpeg), ("Stop all", self.stop_all)):
            button(top, text, command).pack(side="left", padx=(0, 6))
        for var, values in ((self.size, list(SIZES)), (self.fps, ["15", "30", "60"])):
            ttk.Combobox(top, textvariable=var, values=values, width=9,
                         state="readonly").pack(side="right", padx=(6, 0))
        tk.Checkbutton(top, text="PC sound", variable=self.sound, bg=BG, fg=TEXT,
                       selectcolor=GREY, activebackground=BG, activeforeground=TEXT).pack(side="right")
        bar = tk.Frame(root, bg=BG)
        bar.pack(fill="x", padx=10)
        tk.Label(bar, text="Hide titles containing:", bg=BG, fg=MUTED).pack(side="left")
        tk.Entry(bar, textvariable=self.words, bg=CARD, fg=TEXT, insertbackground=TEXT,
                 relief="flat").pack(side="left", fill="x", expand=True, padx=6)
        button(bar, "Show hidden", self.show_hidden).pack(side="left", padx=(0, 6))
        button(bar, "Clear finished", self.clear_finished).pack(side="left")
        self.banner = tk.Label(root, bg=BG, fg=MUTED, anchor="w")
        self.banner.pack(fill="x", padx=10)
        self.tray = tk.Frame(root, bg=BG, height=1)
        self.tray.pack(side="bottom", fill="x", padx=10)
        self.canvas = tk.Canvas(root, bg=BG, highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Button-1>", self.focus_window)
        self.canvas.bind("<Configure>", lambda e: self.layout())
        self.drag, self.dragging, self.overlay = None, False, None
        root.bind_all("<ButtonPress-1>", self.drag_start, add="+")
        root.bind_all("<B1-Motion>", self.drag_move, add="+")
        root.bind_all("<ButtonRelease-1>", self.drag_end, add="+")
        root.bind_all("<Button-3>", self.context_menu, add="+")
        root.bind_all("<Escape>", lambda e: self.select_rows(set()), add="+")
        root.protocol("WM_DELETE_WINDOW", self.close)
        root.update_idletasks()
        self.window = user32.GetAncestor(root.winfo_id(), 2)
        self.check_ffmpeg()
        self.recover()
        # Chrome windows already open at launch are ignored; only windows opened after this are loaded.
        self.baseline = set(chrome_windows())
        self.tick()
    def save(self):
        keys = ("ffmpeg", "folder", "fps", "size", "sound", "words")
        try:
            with open(CONFIG, "w", encoding="utf-8") as f:
                json.dump({k: getattr(self, k).get() for k in keys}, f)
        except OSError:
            pass
    def encoder(self, rate):
        if self.gpu:
            return ["-c:v", "h264_mf", "-hw_encoding", "1",
                    "-rate_control", "pc_vbr", "-b:v", rate]
        return ["-c:v", "libx264", "-preset", "ultrafast", "-b:v", rate]
    def check_ffmpeg(self):
        def run(*args):
            try:
                return subprocess.run([self.ffmpeg.get(), "-hide_banner", *args],
                                      capture_output=True, text=True, errors="replace",
                                      timeout=15, creationflags=NO_WINDOW)
            except (OSError, subprocess.TimeoutExpired):
                return None
        capture = run("-h", "filter=gfxcapture")
        self.ready = bool(capture and "hwnd" in capture.stdout)
        self.gpu = True
        test = run("-f", "lavfi", "-i", "color=s=640x360:d=0.5", "-vf", "format=nv12",
                   *self.encoder("4M"), "-f", "null", "-")
        self.gpu = bool(test and test.returncode == 0)
        status = "Ready (GPU encoding)" if self.gpu else "Ready (GPU unavailable, using CPU)"
        self.banner.config(text=status if self.ready else "Click Locate FFmpeg (8.1+ needed)")
    def recover(self):
        """Bring back recordings that were never answered."""
        folder = self.folder.get()
        if not os.path.isdir(folder):
            return
        for name in sorted(os.listdir(folder)):
            if not name.endswith(".raw.mkv"):
                continue
            base = os.path.join(folder, name[:-8])
            if any(r.base == base for r in self.rows):
                continue
            try:
                with open(base + ".raw.json", encoding="utf-8") as f:
                    meta = json.load(f)
            except (OSError, ValueError):
                meta = {}
            row = Row(self, meta.get("title", name[:-8]), base=base)
            row.offset, row.seconds = meta.get("offset", 0), meta.get("seconds", 0)
            row.state = "ask"
            self.rows.append(row)
    def remove(self, row):
        row.frame.destroy()
        self.rows.remove(row)
    # previews
    def layout(self):
        for row in self.rows:
            row.update()
        tiles = [r for r in self.rows if r.alive()]
        waiting = [r for r in self.rows if not r.alive()]
        for row in waiting:
            if row.frame.winfo_manager() != "pack":
                row.frame.place_forget()
                row.frame.pack(in_=self.tray, fill="x", pady=1)
        if not waiting:
            self.tray.config(height=1)
        self.root.update_idletasks()
        live = {r.hwnd for r in tiles}
        for hwnd in list(self.thumbs):
            if hwnd not in live:
                dwm.DwmUnregisterThumbnail(self.thumbs.pop(hwnd))
        self.canvas.delete("all")
        self.cells = []
        if not tiles:
            return
        sizes = []
        for row in tiles:
            if row.hwnd not in self.thumbs:
                handle = W.HANDLE()
                if dwm.DwmRegisterThumbnail(self.window, row.hwnd, ctypes.byref(handle)) == 0:
                    self.thumbs[row.hwnd] = handle
            size = W.SIZE()
            if row.hwnd in self.thumbs:
                dwm.DwmQueryThumbnailSourceSize(self.thumbs[row.hwnd], ctypes.byref(size))
            sizes.append((max(size.cx, 1), max(size.cy, 1)))
        width, height, count = self.canvas.winfo_width(), self.canvas.winfo_height(), len(tiles)
        head = max(r.frame.winfo_reqheight() for r in tiles)
        # thumbnails are positioned relative to the app window, not the canvas
        ox = self.canvas.winfo_rootx() - self.root.winfo_rootx()
        oy = self.canvas.winfo_rooty() - self.root.winfo_rooty()
        cols = max(range(1, count + 1), key=lambda c: sum(
            max(0, min(width / c / w, (height / math.ceil(count / c) - head) / h)) for w, h in sizes))
        cw, ch = width // cols, height // math.ceil(count / cols)
        for i, (row, (w, h)) in enumerate(zip(tiles, sizes)):
            x, y = i % cols * cw, i // cols * ch
            row.frame.pack_forget()
            row.frame.place(in_=self.canvas, x=x + 3, y=y, width=cw - 6, height=head)
            row.frame.lift()
            self.cells.append((x, y, cw, ch, row.hwnd))
            if row.hwnd not in self.thumbs:
                continue
            scale = max(0, min((cw - 6) / w, (ch - head - 6) / h))
            tw, th = int(w * scale), int(h * scale)
            left, top = ox + x + (cw - tw) // 2, oy + y + head + 2
            shown = not user32.IsIconic(row.hwnd)
            if not shown:
                self.canvas.create_text(x + cw // 2, y + head + 30, text="Minimised", fill=AMBER)
            props = Props(0x1 | 0x8 | 0x10, W.RECT(left, top, left + tw, top + th),
                          W.RECT(), 255, shown, True)
            dwm.DwmUpdateThumbnailProperties(self.thumbs[row.hwnd], ctypes.byref(props))
    def focus_window(self, event):
        for x, y, w, h, hwnd in self.cells:
            if x <= event.x < x + w and y <= event.y < y + h:
                if user32.IsIconic(hwnd):
                    user32.ShowWindow(hwnd, 9)
                user32.SetForegroundWindow(hwnd)
    # ---- pending selection and batch delete ----
    def recording_count(self):
        return sum(r.state in ("starting", "recording", "stopping") for r in self.rows)
    def row_box(self, row):
        """Screen box of a row: its whole tile on the canvas, or its bar in the tray."""
        for x, y, w, h, hwnd in self.cells:
            if row.hwnd and hwnd == row.hwnd:
                return self.canvas.winfo_rootx() + x, self.canvas.winfo_rooty() + y, w, h
        f = row.frame
        return f.winfo_rootx(), f.winfo_rooty(), f.winfo_width(), f.winfo_height()
    def pending_at(self, left, top, right, bottom):
        hits = []
        for row in self.rows:
            if row.state != "ask" or not row.frame.winfo_ismapped():
                continue
            x, y, w, h = self.row_box(row)
            if x <= right and x + w >= left and y <= bottom and y + h >= top:
                hits.append(row)
        return hits
    def selected_rows(self):
        return [r for r in self.rows if r.selected and r.state == "ask"]
    def select_rows(self, rows):
        for row in self.rows:
            row.selected = row in rows
        self.layout()
    def drag_start(self, event):
        self.drag, self.dragging = None, False
        if isinstance(event.widget, (tk.Button, tk.Entry, tk.Checkbutton, ttk.Combobox)):
            return                # let buttons, the filter box and pickers work normally
        self.drag = (event.x_root, event.y_root, bool(event.state & 0x4))   # Ctrl = add to selection
    def drag_move(self, event):
        if not self.drag:
            return
        x0, y0, _ = self.drag
        if not self.dragging and abs(event.x_root - x0) + abs(event.y_root - y0) < 6:
            return
        self.dragging = True
        left, right = sorted((x0, event.x_root))
        top, bottom = sorted((y0, event.y_root))
        if self.overlay is None:
            self.overlay = tk.Toplevel(self.root)
            self.overlay.overrideredirect(True)
            self.overlay.attributes("-topmost", True)
            self.overlay.attributes("-alpha", 0.35)
            self.overlay.configure(bg="#4c7dff")
        self.overlay.geometry(f"{max(1, right - left)}x{max(1, bottom - top)}+{left}+{top}")
        self.overlay.lift()
    def drag_end(self, event):
        if self.overlay is not None:
            self.overlay.destroy()
            self.overlay = None
        if not self.drag:
            return
        x0, y0, additive = self.drag
        self.drag = None
        base = set(self.selected_rows()) if additive else set()
        if self.dragging:
            left, right = sorted((x0, event.x_root))
            top, bottom = sorted((y0, event.y_root))
            self.select_rows(base | set(self.pending_at(left, top, right, bottom)))
        elif additive:
            under = set(self.pending_at(x0, y0, x0, y0))
            self.select_rows(set(self.selected_rows()) ^ under)
        else:
            self.select_rows(set())   # plain click on empty space clears the selection
    def context_menu(self, event):
        under = self.pending_at(event.x_root, event.y_root, event.x_root, event.y_root)
        if under and not under[0].selected:
            self.select_rows({under[0]})
        chosen = self.selected_rows()
        if not chosen:
            return
        menu = tk.Menu(self.root, tearoff=0)
        menu.add_command(label=f"Delete {len(chosen)} selected pending",
                         command=lambda: self.delete_rows(chosen))
        menu.add_command(label="Clear selection", command=lambda: self.select_rows(set()))
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()
    def delete_rows(self, rows):
        """Delete pending recordings at once. No per-item prompt."""
        failed = []
        for row in rows:
            if row.state != "ask":
                continue
            try:
                row.remove_files(".raw.mkv", ".raw.wav", ".raw.json", ".log", ".part.mp4")
            except OSError as exc:
                failed.append(f"{row.title}: {exc}")
                continue
            if row.hwnd:
                # keep the still-open window from being picked up and recorded again
                self.hidden.add(row.hwnd)
            self.remove(row)
        self.layout()
        if failed:
            messagebox.showerror(APP, "Could not delete some recordings. "
                                      "Close the preview player first.\n\n" + "\n".join(failed[:10]))
    def show_hidden(self):
        self.hidden.clear()
    def clear_finished(self):
        for row in list(self.rows):
            if row.state in ("done", "failed") and not row.alive():
                self.remove(row)
        self.layout()
    def tick(self):
        try:
            windows = chrome_windows()
            self.hidden &= set(windows)
            self.baseline &= set(windows)   # forget launch-time windows once they close
            words = [w.strip().lower() for w in self.words.get().split(",") if w.strip()]
            def filtered(title):
                return any(w in title.lower() for w in words)
            for row in list(self.rows):
                if not row.hwnd:
                    continue
                if not row.alive():
                    row.stop()
                    if row.state == "idle":
                        self.remove(row)
                    continue
                if row.hwnd in windows:
                    row.title = windows[row.hwnd]    # latest title; used when the files are named
                if row.state == "idle":
                    if filtered(row.title):
                        self.remove(row)
                elif row.state in ("done", "failed") and filtered(windows.get(row.hwnd, row.title)):
                    row.hwnd = None
            used = {r.hwnd for r in self.rows}
            for hwnd, title in windows.items():
                if hwnd not in used and hwnd not in self.hidden and hwnd not in self.baseline and not filtered(title):
                    row = Row(self, title, hwnd)
                    row.auto = True           # start recording once the window size settles
                    self.rows.append(row)
            for row in self.rows:
                if row.auto and row.state == "idle":
                    row.record(auto=True)     # respects MAX_RECORDINGS; waits if full
            if not any(r.state == "processing" for r in self.rows):
                queued = next((r for r in self.rows if r.state == "queued"), None)
                if queued:
                    queued.process()
            self.layout()
        finally:
            self.root.after(500, self.tick)
    def open_folder(self):
        os.makedirs(self.folder.get(), exist_ok=True)
        os.startfile(self.folder.get())
    def choose_folder(self):
        path = filedialog.askdirectory()
        if path:
            self.folder.set(os.path.normpath(path))
            self.save()
            self.recover()
    def choose_ffmpeg(self):
        path = filedialog.askopenfilename(filetypes=[("FFmpeg", "ffmpeg.exe")])
        if path:
            self.ffmpeg.set(os.path.normpath(path))
            self.check_ffmpeg()
            self.save()
    def stop_all(self):
        for row in self.rows:
            row.stop()
    def close(self):
        if not self.closing:
            if any(r.state in BUSY for r in self.rows) and not messagebox.askyesno(
                    APP, "Stop and exit? Unfinished recordings will ask again next time."):
                return
            self.closing = True
            self.save()
        for row in self.rows:
            row.stop()
            row.cancel()
        if any(r.state in BUSY for r in self.rows):
            self.root.after(200, self.close)
        else:
            self.root.destroy()
if __name__ == "__main__":
    window = tk.Tk()
    App(window)
    window.mainloop()