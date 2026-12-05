import ast
import math
import operator
import time
import tkinter as tk
from tkinter import messagebox, ttk


class SafeCalculatorEngine:
    """Evaluates arithmetic expressions safely using Python's Abstract Syntax Tree (AST)."""

    OPERATORS = {
        ast.Add: operator.add,
        ast.Sub: operator.sub,
        ast.Mult: operator.mul,
        ast.Div: operator.truediv,
        ast.FloorDiv: operator.floordiv,
        ast.Mod: operator.mod,
        ast.Pow: operator.pow,
        ast.USub: operator.neg,
        ast.UAdd: operator.pos,
    }

    @classmethod
    def evaluate(cls, expression: str) -> float | int:
        # Normalize visual symbols to standard Python operators
        sanitized = expression.replace("×", "*").replace("÷", "/").replace("^", "**")
        tree = ast.parse(sanitized, mode="eval")
        return cls._eval_node(tree.body)

    @classmethod
    def _eval_node(cls, node: ast.AST) -> float | int:
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return node.value
        if isinstance(node, ast.BinOp) and type(node.op) in cls.OPERATORS:
            left = cls._eval_node(node.left)
            right = cls._eval_node(node.right)
            return cls.OPERATORS[type(node.op)](left, right)
        if isinstance(node, ast.UnaryOp) and type(node.op) in cls.OPERATORS:
            operand = cls._eval_node(node.operand)
            return cls.OPERATORS[type(node.op)](operand)
        raise ValueError("Unsupported mathematical expression")


class UtilitySuiteApp(tk.Tk):
    """Unified GUI application housing a Calculator, Stopwatch, and Countdown Timer."""

    def __init__(self) -> None:
        super().__init__()
        self.title("Python Utility Suite: Calculator, Stopwatch & Timer")
        self.geometry("420x520")
        self.minsize(380, 480)
        self.configure(bg="#1e1e2e")

        self._configure_styles()

        # Main tabbed container
        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=12)

        self.calc_tab = ttk.Frame(self.notebook, style="Card.TFrame")
        self.stopwatch_tab = ttk.Frame(self.notebook, style="Card.TFrame")
        self.timer_tab = ttk.Frame(self.notebook, style="Card.TFrame")

        self.notebook.add(self.calc_tab, text="  Calculator  ")
        self.notebook.add(self.stopwatch_tab, text="  Stopwatch  ")
        self.notebook.add(self.timer_tab, text="  Timer  ")

        self._build_calculator()
        self._build_stopwatch()
        self._build_timer()

    def _configure_styles(self) -> None:
        style = ttk.Style(self)
        style.theme_use("clam")

        bg_dark = "#1e1e2e"
        bg_card = "#282a36"
        fg_text = "#f8f8f2"
        accent = "#6272a4"

        style.configure("TNotebook", background=bg_dark, borderwidth=0)
        style.configure(
            "TNotebook.Tab",
            background="#343746",
            foreground=fg_text,
            padding=[14, 8],
            font=("Segoe UI", 10, "bold"),
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", accent)],
            foreground=[("selected", "#ffffff")],
        )
        style.configure("Card.TFrame", background=bg_card)
        style.configure(
            "TLabel",
            background=bg_card,
            foreground=fg_text,
            font=("Segoe UI", 11),
        )

    # =========================================================================
    # 1. CALCULATOR MODULE
    # =========================================================================
    def _build_calculator(self) -> None:
        self.calc_var = tk.StringVar(value="")

        display = tk.Entry(
            self.calc_tab,
            textvariable=self.calc_var,
            font=("Consolas", 22, "bold"),
            justify="right",
            bg="#191a21",
            fg="#50fa7b",
            insertbackground="#f8f8f2",
            relief="flat",
            bd=12,
        )
        display.pack(fill="x", padx=14, pady=(16, 12))
        display.bind("<Return>", lambda _: self._calc_evaluate())

        btn_frame = tk.Frame(self.calc_tab, bg="#282a36")
        btn_frame.pack(fill="both", expand=True, padx=14, pady=(0, 14))

        buttons = [
            ["C", "(", ")", "÷"],
            ["7", "8", "9", "×"],
            ["4", "5", "6", "-"],
            ["1", "2", "3", "+"],
            ["0", ".", "⌫", "="],
        ]

        for r_idx, row in enumerate(buttons):
            btn_frame.rowconfigure(r_idx, weight=1)
            for c_idx, char in enumerate(row):
                btn_frame.columnconfigure(c_idx, weight=1)

                if char == "=":
                    bg_color, fg_color = "#50fa7b", "#1e1e2e"
                elif char in {"C", "⌫"}:
                    bg_color, fg_color = "#ff5555", "#ffffff"
                elif char in {"÷", "×", "-", "+", "(", ")"}:
                    bg_color, fg_color = "#44475a", "#8be9fd"
                else:
                    bg_color, fg_color = "#343746", "#f8f8f2"

                btn = tk.Button(
                    btn_frame,
                    text=char,
                    font=("Segoe UI", 14, "bold"),
                    bg=bg_color,
                    fg=fg_color,
                    activebackground="#6272a4",
                    activeforeground="#ffffff",
                    relief="flat",
                    cursor="hand2",
                    command=lambda ch=char: self._on_calc_button(ch),
                )
                btn.grid(row=r_idx, column=c_idx, sticky="nsew", padx=4, pady=4)

    def _on_calc_button(self, char: str) -> None:
        current = self.calc_var.get()
        if current == "Error":
            current = ""

        if char == "C":
            self.calc_var.set("")
        elif char == "⌫":
            self.calc_var.set(current[:-1])
        elif char == "=":
            self._calc_evaluate()
        else:
            self.calc_var.set(current + char)

    def _calc_evaluate(self) -> None:
        expr = self.calc_var.get().strip()
        if not expr:
            return
        try:
            result = SafeCalculatorEngine.evaluate(expr)
            # Strip trailing .0 for clean integer display
            if isinstance(result, float) and result.is_integer():
                result = int(result)
            else:
                result = round(result, 10)
            self.calc_var.set(str(result))
        except ZeroDivisionError:
            messagebox.showerror("Math Error", "Division by zero is undefined.")
            self.calc_var.set("Error")
        except Exception:
            self.calc_var.set("Error")

    # =========================================================================
    # 2. STOPWATCH MODULE
    # =========================================================================
    def _build_stopwatch(self) -> None:
        self.sw_running = False
        self.sw_start_time = 0.0
        self.sw_accumulated = 0.0
        self.sw_last_lap = 0.0
        self.sw_lap_count = 0

        self.sw_display = tk.Label(
            self.stopwatch_tab,
            text="00:00:00.00",
            font=("Consolas", 30, "bold"),
            bg="#191a21",
            fg="#8be9fd",
            pady=20,
        )
        self.sw_display.pack(fill="x", padx=16, pady=(20, 16))

        controls = tk.Frame(self.stopwatch_tab, bg="#282a36")
        controls.pack(fill="x", padx=16, pady=(0, 14))

        self.sw_start_btn = tk.Button(
            controls,
            text="Start",
            font=("Segoe UI", 11, "bold"),
            bg="#50fa7b",
            fg="#1e1e2e",
            relief="flat",
            width=10,
            pady=8,
            cursor="hand2",
            command=self._sw_toggle,
        )
        self.sw_start_btn.pack(side="left", expand=True, padx=4)

        self.sw_lap_btn = tk.Button(
            controls,
            text="Lap",
            font=("Segoe UI", 11, "bold"),
            bg="#44475a",
            fg="#f8f8f2",
            relief="flat",
            width=10,
            pady=8,
            cursor="hand2",
            state="disabled",
            command=self._sw_record_lap,
        )
        self.sw_lap_btn.pack(side="left", expand=True, padx=4)

        self.sw_reset_btn = tk.Button(
            controls,
            text="Reset",
            font=("Segoe UI", 11, "bold"),
            bg="#ff5555",
            fg="#ffffff",
            relief="flat",
            width=10,
            pady=8,
            cursor="hand2",
            command=self._sw_reset,
        )
        self.sw_reset_btn.pack(side="left", expand=True, padx=4)

        # Scrollable lap history
        lap_frame = tk.Frame(self.stopwatch_tab, bg="#282a36")
        lap_frame.pack(fill="both", expand=True, padx=16, pady=(0, 16))

        scrollbar = tk.Scrollbar(lap_frame)
        scrollbar.pack(side="right", fill="y")

        self.lap_listbox = tk.Listbox(
            lap_frame,
            font=("Consolas", 10),
            bg="#191a21",
            fg="#f8f8f2",
            selectbackground="#6272a4",
            relief="flat",
            yscrollcommand=scrollbar.set,
        )
        self.lap_listbox.pack(side="left", fill="both", expand=True)
        scrollbar.config(command=self.lap_listbox.yview)

    @staticmethod
    def _format_stopwatch(seconds: float) -> str:
        hrs = int(seconds // 3600)
        mins = int((seconds % 3600) // 60)
        secs = int(seconds % 60)
        centisecs = int((seconds - int(seconds)) * 100)
        return f"{hrs:02d}:{mins:02d}:{secs:02d}.{centisecs:02d}"

    def _sw_toggle(self) -> None:
        if not self.sw_running:
            self.sw_running = True
            self.sw_start_time = time.perf_counter()
            self.sw_start_btn.config(text="Pause", bg="#ffb86c")
            self.sw_lap_btn.config(state="normal")
            self._sw_tick()
        else:
            self.sw_running = False
            self.sw_accumulated += time.perf_counter() - self.sw_start_time
            self.sw_start_btn.config(text="Resume", bg="#50fa7b")
            self.sw_lap_btn.config(state="disabled")

    def _sw_tick(self) -> None:
        if self.sw_running:
            elapsed = self.sw_accumulated + (time.perf_counter() - self.sw_start_time)
            self.sw_display.config(text=self._format_stopwatch(elapsed))
            self.after(20, self._sw_tick)

    def _sw_record_lap(self) -> None:
        if not self.sw_running:
            return
        total = self.sw_accumulated + (time.perf_counter() - self.sw_start_time)
        split = total - self.sw_last_lap
        self.sw_last_lap = total
        self.sw_lap_count += 1
        entry = (
            f"Lap {self.sw_lap_count:02d}  |  "
            f"Split: {self._format_stopwatch(split)}  |  "
            f"Total: {self._format_stopwatch(total)}"
        )
        self.lap_listbox.insert(0, entry)

    def _sw_reset(self) -> None:
        self.sw_running = False
        self.sw_accumulated = 0.0
        self.sw_last_lap = 0.0
        self.sw_lap_count = 0
        self.sw_display.config(text="00:00:00.00")
        self.sw_start_btn.config(text="Start", bg="#50fa7b")
        self.sw_lap_btn.config(state="disabled")
        self.lap_listbox.delete(0, tk.END)

    # =========================================================================
    # 3. COUNTDOWN TIMER MODULE
    # =========================================================================
    def _build_timer(self) -> None:
        self.tm_running = False
        self.tm_remaining = 0.0
        self.tm_end_time = 0.0

        self.tm_display = tk.Label(
            self.timer_tab,
            text="00:01:00",
            font=("Consolas", 34, "bold"),
            bg="#191a21",
            fg="#bd93f9",
            pady=24,
        )
        self.tm_display.pack(fill="x", padx=16, pady=(20, 18))

        # Duration input spinboxes
        input_frame = tk.Frame(self.timer_tab, bg="#282a36")
        input_frame.pack(pady=8)

        self.hr_var = tk.StringVar(value="0")
        self.min_var = tk.StringVar(value="1")
        self.sec_var = tk.StringVar(value="0")

        for col, (label_text, var, max_val) in enumerate(
            [("Hours", self.hr_var, 99), ("Minutes", self.min_var, 59), ("Seconds", self.sec_var, 59)]
        ):
            ttk.Label(input_frame, text=label_text).grid(row=0, column=col, padx=10, pady=(0, 4))
            spin = tk.Spinbox(
                input_frame,
                from_=0,
                to=max_val,
                textvariable=var,
                width=5,
                font=("Consolas", 14, "bold"),
                justify="center",
                bg="#191a21",
                fg="#f8f8f2",
                buttonbackground="#44475a",
                relief="flat",
                command=self._tm_sync_preview,
            )
            spin.grid(row=1, column=col, padx=10)
            spin.bind("<KeyRelease>", lambda _: self._tm_sync_preview())

        # Quick preset buttons
        preset_frame = tk.Frame(self.timer_tab, bg="#282a36")
        preset_frame.pack(pady=16)

        for label, secs in [("1 Min", 60), ("5 Min", 300), ("15 Min", 900), ("25 Min", 1500)]:
            tk.Button(
                preset_frame,
                text=label,
                font=("Segoe UI", 9, "bold"),
                bg="#44475a",
                fg="#f8f8f2",
                relief="flat",
                padx=10,
                pady=5,
                cursor="hand2",
                command=lambda s=secs: self._tm_apply_preset(s),
            ).pack(side="left", padx=5)

        # Action controls
        btn_frame = tk.Frame(self.timer_tab, bg="#282a36")
        btn_frame.pack(fill="x", padx=16, pady=12)

        self.tm_start_btn = tk.Button(
            btn_frame,
            text="Start",
            font=("Segoe UI", 11, "bold"),
            bg="#50fa7b",
            fg="#1e1e2e",
            relief="flat",
            width=12,
            pady=8,
            cursor="hand2",
            command=self._tm_toggle,
        )
        self.tm_start_btn.pack(side="left", expand=True, padx=6)

        self.tm_reset_btn = tk.Button(
            btn_frame,
            text="Reset",
            font=("Segoe UI", 11, "bold"),
            bg="#ff5555",
            fg="#ffffff",
            relief="flat",
            width=12,
            pady=8,
            cursor="hand2",
            command=self._tm_reset,
        )
        self.tm_reset_btn.pack(side="left", expand=True, padx=6)

    @staticmethod
    def _format_timer(total_seconds: int) -> str:
        hrs = total_seconds // 3600
        mins = (total_seconds % 3600) // 60
        secs = total_seconds % 60
        return f"{hrs:02d}:{mins:02d}:{secs:02d}"

    def _tm_read_inputs(self) -> int:
        try:
            h = max(0, int(self.hr_var.get() or 0))
            m = max(0, int(self.min_var.get() or 0))
            s = max(0, int(self.sec_var.get() or 0))
            return h * 3600 + m * 60 + s
        except ValueError:
            return 0

    def _tm_sync_preview(self) -> None:
        if not self.tm_running and self.tm_remaining == 0:
            total = self._tm_read_inputs()
            self.tm_display.config(text=self._format_timer(total))

    def _tm_apply_preset(self, total_seconds: int) -> None:
        self._tm_reset()
        self.hr_var.set(str(total_seconds // 3600))
        self.min_var.set(str((total_seconds % 3600) // 60))
        self.sec_var.set(str(total_seconds % 60))
        self.tm_display.config(text=self._format_timer(total_seconds))

    def _tm_toggle(self) -> None:
        if not self.tm_running:
            if self.tm_remaining <= 0:
                self.tm_remaining = float(self._tm_read_inputs())
            if self.tm_remaining <= 0:
                messagebox.showwarning("Invalid Duration", "Set a timer duration greater than zero.")
                return
            self.tm_running = True
            self.tm_end_time = time.perf_counter() + self.tm_remaining
            self.tm_start_btn.config(text="Pause", bg="#ffb86c")
            self._tm_tick()
        else:
            self.tm_running = False
            self.tm_remaining = max(0.0, self.tm_end_time - time.perf_counter())
            self.tm_start_btn.config(text="Resume", bg="#50fa7b")

    def _tm_tick(self) -> None:
        if not self.tm_running:
            return
        remaining = self.tm_end_time - time.perf_counter()
        if remaining <= 0:
            self.tm_running = False
            self.tm_remaining = 0.0
            self.tm_display.config(text="00:00:00", fg="#ff5555")
            self.tm_start_btn.config(text="Start", bg="#50fa7b")
            self.bell()
            messagebox.showinfo("Timer Complete", "Countdown finished!")
            self.tm_display.config(fg="#bd93f9")
            self._tm_sync_preview()
        else:
            self.tm_display.config(text=self._format_timer(math.ceil(remaining)))
            self.after(100, self._tm_tick)

    def _tm_reset(self) -> None:
        self.tm_running = False
        self.tm_remaining = 0.0
        self.tm_start_btn.config(text="Start", bg="#50fa7b")
        self.tm_display.config(fg="#bd93f9")
        self._tm_sync_preview()


if __name__ == "__main__":
    app = UtilitySuiteApp()
    app.mainloop()