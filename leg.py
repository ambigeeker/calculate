import ast
import csv
from datetime import datetime
import math
import operator
import re
import time
import tkinter as tk
from tkinter import filedialog, messagebox, ttk


class SafeCalculatorEngine:
    """Evaluates arithmetic and scientific expressions safely via AST whitelisting."""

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

    CONSTANTS = {
        "pi": math.pi,
        "π": math.pi,
        "e": math.e,
        "tau": math.tau,
    }

    FUNC_NAMES = (
        "asin",
        "acos",
        "atan",
        "sinh",
        "cosh",
        "tanh",
        "sin",
        "cos",
        "tan",
        "log",
        "ln",
        "sqrt",
        "cbrt",
        "abs",
        "fact",
    )

    @classmethod
    def evaluate(cls, expression: str, deg_mode: bool = True) -> float | int:
        sanitized = cls._preprocess(expression)
        tree = ast.parse(sanitized, mode="eval")
        return cls._eval_node(tree.body, deg_mode=deg_mode)

    @classmethod
    def _preprocess(cls, expression: str) -> str:
        expr = expression.strip()

        # Auto-balance unclosed left parentheses
        open_count = expr.count("(")
        close_count = expr.count(")")
        if open_count > close_count:
            expr += ")" * (open_count - close_count)

        # Normalize visual math symbols
        expr = (
            expr.replace("×", "*")
            .replace("÷", "/")
            .replace("−", "-")
            .replace("^", "**")
            .replace("∛(", "cbrt(")
            .replace("∛", "cbrt")
            .replace("√(", "sqrt(")
            .replace("√", "sqrt")
        )

        # Convert postfix factorial (!) to fact(...) from inner to outer
        expr = cls._rewrite_factorials(expr)

        # Protect scientific notation literals (e.g., 1.5e-3, 2E+6, 4e5) before implicit *
        sci_literals: list[str] = []

        def _stash_sci(match: re.Match) -> str:
            sci_literals.append(match.group(0))
            return f"__SCI_{len(sci_literals) - 1}__"

        expr = re.sub(r"\b\d+(?:\.\d+)?[eE][+-]?\d+\b", _stash_sci, expr)

        func_pattern = "|".join(cls.FUNC_NAMES)
        expr = re.sub(
            rf"(\d|\)|π|pi|tau|\be)(?=\(|π|pi|tau|\be\b|{func_pattern})",
            r"\1*",
            expr,
        )
        expr = re.sub(r"(\)|π|pi|tau|\be)(?=\d)", r"\1*", expr)

        for idx, literal in enumerate(sci_literals):
            expr = expr.replace(f"__SCI_{idx}__", literal)

        return expr

    @staticmethod
    def _rewrite_factorials(expr: str) -> str:
        while True:
            updated = re.sub(r"(\d+(?:\.\d+)?|π|pi|tau|\be)!", r"fact(\1)", expr)
            if updated == expr:
                break
            expr = updated

        while ")!" in expr:
            bang_idx = expr.index(")!")
            depth = 0
            start_idx = -1
            for i in range(bang_idx, -1, -1):
                if expr[i] == ")":
                    depth += 1
                elif expr[i] == "(":
                    depth -= 1
                    if depth == 0:
                        start_idx = i
                        break
            if start_idx == -1:
                break
            inner = expr[start_idx : bang_idx + 1]
            expr = expr[:start_idx] + f"fact{inner}" + expr[bang_idx + 2 :]
        return expr

    @classmethod
    def _get_functions(cls, deg_mode: bool) -> dict:
        def _trig(fn):
            return (lambda x: fn(math.radians(x))) if deg_mode else fn

        def _inv_trig(fn):
            def _wrapped(x: float) -> float:
                if x < -1.0 or x > 1.0:
                    raise ValueError("Inverse sin/cos input must be within [-1, 1]")
                res = fn(x)
                return math.degrees(res) if deg_mode else res

            return _wrapped

        def _atan(x: float) -> float:
            res = math.atan(x)
            return math.degrees(res) if deg_mode else res

        def _tan(x: float) -> float:
            rad = math.radians(x) if deg_mode else x
            if abs(math.cos(rad)) < 1e-12:
                raise ValueError("Tangent is undefined at odd multiples of 90° (π/2)")
            return math.tan(rad)

        def _log10(x: float) -> float:
            if x <= 0:
                raise ValueError("Logarithm is undefined for zero or negative values")
            return math.log10(x)

        def _ln(x: float) -> float:
            if x <= 0:
                raise ValueError("Natural log is undefined for zero or negative values")
            return math.log(x)

        def _sqrt(x: float) -> float:
            if x < 0:
                raise ValueError("Square root of a negative number is not real")
            return math.sqrt(x)

        def _cbrt(x: float) -> float:
            return math.copysign(abs(x) ** (1.0 / 3.0), x)

        def _factorial(x: float | int) -> int:
            if isinstance(x, float):
                if not x.is_integer():
                    raise ValueError("Factorial requires a non-negative integer")
                x = int(x)
            if not isinstance(x, int) or x < 0:
                raise ValueError("Factorial requires a non-negative integer")
            if x > 170:
                raise ValueError("Factorial input exceeds 170 (floating-point limit)")
            return math.factorial(x)

        return {
            "sin": _trig(math.sin),
            "cos": _trig(math.cos),
            "tan": _tan,
            "asin": _inv_trig(math.asin),
            "acos": _inv_trig(math.acos),
            "atan": _atan,
            "sinh": math.sinh,
            "cosh": math.cosh,
            "tanh": math.tanh,
            "log": _log10,
            "ln": _ln,
            "sqrt": _sqrt,
            "cbrt": _cbrt,
            "abs": abs,
            "fact": _factorial,
        }

    @classmethod
    def _eval_node(cls, node: ast.AST, deg_mode: bool) -> float | int:
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return node.value

        if isinstance(node, ast.Name) and node.id in cls.CONSTANTS:
            return cls.CONSTANTS[node.id]

        if isinstance(node, ast.BinOp) and type(node.op) in cls.OPERATORS:
            left = cls._eval_node(node.left, deg_mode)
            right = cls._eval_node(node.right, deg_mode)
            return cls.OPERATORS[type(node.op)](left, right)

        if isinstance(node, ast.UnaryOp) and type(node.op) in cls.OPERATORS:
            operand = cls._eval_node(node.operand, deg_mode)
            return cls.OPERATORS[type(node.op)](operand)

        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.keywords:
                raise ValueError("Invalid function call syntax")
            functions = cls._get_functions(deg_mode)
            func_name = node.func.id
            if func_name not in functions:
                raise ValueError(f"Unsupported function: '{func_name}'")
            if len(node.args) != 1:
                raise ValueError(f"'{func_name}' expects exactly 1 argument")
            arg_val = cls._eval_node(node.args[0], deg_mode)
            return functions[func_name](arg_val)

        raise ValueError("Invalid mathematical expression")


class EngineeringUnitConverter:
    """High-precision physical unit converter across six core engineering domains."""

    CATEGORIES = ("Length", "Mass", "Temperature", "Pressure", "Energy", "Power")

    # Maps Category -> { display_label: (symbol, factor_to_SI_base) }
    LINEAR_UNITS: dict[str, dict[str, tuple[str, float]]] = {
        "Length": {
            "Meter (m)": ("m", 1.0),
            "Kilometer (km)": ("km", 1_000.0),
            "Centimeter (cm)": ("cm", 0.01),
            "Millimeter (mm)": ("mm", 0.001),
            "Micrometer (µm)": ("µm", 1e-6),
            "Nanometer (nm)": ("nm", 1e-9),
            "Inch (in)": ("in", 0.0254),
            "Foot (ft)": ("ft", 0.3048),
            "Yard (yd)": ("yd", 0.9144),
            "Mile (mi)": ("mi", 1_609.344),
            "Nautical Mile (nmi)": ("nmi", 1_852.0),
        },
        "Mass": {
            "Kilogram (kg)": ("kg", 1.0),
            "Gram (g)": ("g", 0.001),
            "Milligram (mg)": ("mg", 1e-6),
            "Microgram (µg)": ("µg", 1e-9),
            "Metric Ton (t)": ("t", 1_000.0),
            "Pound (lb)": ("lb", 0.45359237),
            "Ounce (oz)": ("oz", 0.45359237 / 16.0),
            "Short Ton US (ton)": ("ton", 907.18474),
            "Slug (slug)": ("slug", 0.45359237 * 9.80665 / 0.3048),
        },
        "Pressure": {
            "Pascal (Pa)": ("Pa", 1.0),
            "Kilopascal (kPa)": ("kPa", 1e3),
            "Megapascal (MPa)": ("MPa", 1e6),
            "Gigapascal (GPa)": ("GPa", 1e9),
            "Bar (bar)": ("bar", 1e5),
            "Millibar (mbar)": ("mbar", 100.0),
            "Atmosphere (atm)": ("atm", 101_325.0),
            "Pound / sq in (psi)": ("psi", 0.45359237 * 9.80665 / (0.0254**2)),
            "Kip / sq in (ksi)": ("ksi", 1_000.0 * 0.45359237 * 9.80665 / (0.0254**2)),
            "Torr / mmHg (mmHg)": ("mmHg", 101_325.0 / 760.0),
            "Inch of Mercury (inHg)": ("inHg", 3_386.389),
        },
        "Energy": {
            "Joule (J)": ("J", 1.0),
            "Kilojoule (kJ)": ("kJ", 1e3),
            "Megajoule (MJ)": ("MJ", 1e6),
            "Calorie (cal)": ("cal", 4.184),
            "Kilocalorie (kcal)": ("kcal", 4_184.0),
            "Watt-hour (Wh)": ("Wh", 3_600.0),
            "Kilowatt-hour (kWh)": ("kWh", 3.6e6),
            "British Thermal Unit (BTU)": ("BTU", 1_055.05585262),
            "Foot-pound (ft·lbf)": ("ft·lbf", 0.45359237 * 9.80665 * 0.3048),
            "Electronvolt (eV)": ("eV", 1.602176634e-19),
        },
        "Power": {
            "Watt (W)": ("W", 1.0),
            "Kilowatt (kW)": ("kW", 1e3),
            "Megawatt (MW)": ("MW", 1e6),
            "Horsepower Mech (hp)": ("hp", 550.0 * 0.45359237 * 9.80665 * 0.3048),
            "Horsepower Metric (PS)": ("PS", 75.0 * 9.80665),
            "BTU per hour (BTU/h)": ("BTU/h", 1_055.05585262 / 3_600.0),
            "Foot-pound / sec (ft·lbf/s)": ("ft·lbf/s", 0.45359237 * 9.80665 * 0.3048),
            "Ton of Refrigeration (TR)": ("TR", 12_000.0 * 1_055.05585262 / 3_600.0),
        },
    }

    TEMP_UNITS: dict[str, str] = {
        "Celsius (°C)": "°C",
        "Fahrenheit (°F)": "°F",
        "Kelvin (K)": "K",
        "Rankine (°R)": "°R",
    }

    DEFAULT_PAIRS: dict[str, tuple[str, str]] = {
        "Length": ("Millimeter (mm)", "Inch (in)"),
        "Mass": ("Kilogram (kg)", "Pound (lb)"),
        "Temperature": ("Celsius (°C)", "Fahrenheit (°F)"),
        "Pressure": ("Megapascal (MPa)", "Pound / sq in (psi)"),
        "Energy": ("Kilojoule (kJ)", "British Thermal Unit (BTU)"),
        "Power": ("Kilowatt (kW)", "Horsepower Mech (hp)"),
    }

    @classmethod
    def get_unit_names(cls, category: str) -> list[str]:
        if category == "Temperature":
            return list(cls.TEMP_UNITS.keys())
        return list(cls.LINEAR_UNITS[category].keys())

    @classmethod
    def get_symbol(cls, category: str, unit_name: str) -> str:
        if category == "Temperature":
            return cls.TEMP_UNITS[unit_name]
        return cls.LINEAR_UNITS[category][unit_name][0]

    @classmethod
    def to_kelvin(cls, value: float, unit_name: str) -> float:
        if unit_name == "Celsius (°C)":
            return value + 273.15
        if unit_name == "Fahrenheit (°F)":
            return (value - 32.0) * (5.0 / 9.0) + 273.15
        if unit_name == "Kelvin (K)":
            return value
        if unit_name == "Rankine (°R)":
            return value * (5.0 / 9.0)
        raise ValueError(f"Unknown temperature unit: {unit_name}")

    @classmethod
    def from_kelvin(cls, kelvin: float, unit_name: str) -> float:
        if unit_name == "Celsius (°C)":
            return kelvin - 273.15
        if unit_name == "Fahrenheit (°F)":
            return (kelvin - 273.15) * (9.0 / 5.0) + 32.0
        if unit_name == "Kelvin (K)":
            return kelvin
        if unit_name == "Rankine (°R)":
            return kelvin * (9.0 / 5.0)
        raise ValueError(f"Unknown temperature unit: {unit_name}")

    @classmethod
    def convert(cls, category: str, value: float, from_unit: str, to_unit: str) -> float:
        if from_unit == to_unit:
            return value
        if category == "Temperature":
            kelvin = cls.to_kelvin(value, from_unit)
            return cls.from_kelvin(kelvin, to_unit)

        units = cls.LINEAR_UNITS[category]
        base_si = value * units[from_unit][1]
        return base_si / units[to_unit][1]

    @classmethod
    def convert_all(
        cls, category: str, value: float, from_unit: str
    ) -> list[tuple[str, str, float]]:
        results = []
        for target_name in cls.get_unit_names(category):
            converted = cls.convert(category, value, from_unit, target_name)
            symbol = cls.get_symbol(category, target_name)
            results.append((target_name, symbol, converted))
        return results

    @classmethod
    def describe_relation(cls, category: str, from_unit: str, to_unit: str) -> str:
        s_from = cls.get_symbol(category, from_unit)
        s_to = cls.get_symbol(category, to_unit)
        if from_unit == to_unit:
            return f"Identity: 1 {s_from} = 1 {s_to}"

        if category == "Temperature":
            formulas = {
                ("Celsius (°C)", "Fahrenheit (°F)"): "T(°F) = T(°C) × 9/5 + 32",
                ("Fahrenheit (°F)", "Celsius (°C)"): "T(°C) = (T(°F) − 32) × 5/9",
                ("Celsius (°C)", "Kelvin (K)"): "T(K) = T(°C) + 273.15",
                ("Kelvin (K)", "Celsius (°C)"): "T(°C) = T(K) − 273.15",
                ("Fahrenheit (°F)", "Kelvin (K)"): "T(K) = (T(°F) − 32) × 5/9 + 273.15",
                ("Kelvin (K)", "Fahrenheit (°F)"): "T(°F) = (T(K) − 273.15) × 9/5 + 32",
                ("Kelvin (K)", "Rankine (°R)"): "T(°R) = T(K) × 9/5",
                ("Rankine (°R)", "Kelvin (K)"): "T(K) = T(°R) × 5/9",
                ("Celsius (°C)", "Rankine (°R)"): "T(°R) = (T(°C) + 273.15) × 9/5",
                ("Rankine (°R)", "Celsius (°C)"): "T(°C) = (T(°R) − 491.67) × 5/9",
                ("Fahrenheit (°F)", "Rankine (°R)"): "T(°R) = T(°F) + 459.67",
                ("Rankine (°R)", "Fahrenheit (°F)"): "T(°F) = T(°R) − 459.67",
            }
            return formulas.get((from_unit, to_unit), f"{s_from} → {s_to}")

        factor = cls.convert(category, 1.0, from_unit, to_unit)
        return f"1 {s_from} = {factor:.8g} {s_to}"


class UtilitySuiteApp(tk.Tk):
    """Unified Python desktop utility suite: Calculator, Stopwatch, Timer & Unit Converter."""

    APP_TITLE = "Python Utility Suite"

    def __init__(self) -> None:
        super().__init__()
        self.title(self.APP_TITLE)
        self.geometry("560x740")
        self.minsize(500, 660)
        self.configure(bg="#181825")

        self._select_fonts()
        self._configure_styles()

        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=(12, 6))

        self.calc_tab = ttk.Frame(self.notebook, style="Card.TFrame")
        self.stopwatch_tab = ttk.Frame(self.notebook, style="Card.TFrame")
        self.timer_tab = ttk.Frame(self.notebook, style="Card.TFrame")
        self.converter_tab = ttk.Frame(self.notebook, style="Card.TFrame")

        self.notebook.add(self.calc_tab, text="  Calculator  ")
        self.notebook.add(self.stopwatch_tab, text="  Stopwatch  ")
        self.notebook.add(self.timer_tab, text="  Timer  ")
        self.notebook.add(self.converter_tab, text="  Converter  ")

        self._build_calculator()
        self._build_stopwatch()
        self._build_timer()
        self._build_converter()
        self._build_status_bar()
        self._bind_global_shortcuts()

    def _select_fonts(self) -> None:
        ws = self.tk.call("tk", "windowingsystem")
        if ws == "aqua":
            self.ui_font = "SF Pro Text"
            self.mono_font = "Menlo"
        elif ws == "win32":
            self.ui_font = "Segoe UI"
            self.mono_font = "Consolas"
        else:
            self.ui_font = "DejaVu Sans"
            self.mono_font = "DejaVu Sans Mono"

    def _configure_styles(self) -> None:
        style = ttk.Style(self)
        style.theme_use("clam")

        bg_dark = "#181825"
        bg_card = "#1e1e2e"
        fg_text = "#cdd6f4"
        accent = "#45475a"

        style.configure("TNotebook", background=bg_dark, borderwidth=0)
        style.configure(
            "TNotebook.Tab",
            background="#282a36",
            foreground="#a6adc8",
            padding=[14, 8],
            font=(self.ui_font, 10, "bold"),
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
            font=(self.ui_font, 10),
        )
        style.configure(
            "TCheckbutton",
            background=bg_card,
            foreground=fg_text,
            font=(self.ui_font, 10),
        )
        style.map("TCheckbutton", background=[("active", bg_card)])

        # Dark-themed Combobox styling for Linux, macOS, and Windows
        style.configure(
            "Dark.TCombobox",
            fieldbackground="#11111b",
            background="#313244",
            foreground="#cdd6f4",
            arrowcolor="#89b4fa",
            bordercolor="#313244",
            lightcolor="#313244",
            darkcolor="#313244",
            padding=6,
        )
        style.map(
            "Dark.TCombobox",
            fieldbackground=[("readonly", "#11111b")],
            selectbackground=[("readonly", "#11111b")],
            selectforeground=[("readonly", "#cdd6f4")],
        )
        self.option_add("*TCombobox*Listbox.background", "#11111b")
        self.option_add("*TCombobox*Listbox.foreground", "#cdd6f4")
        self.option_add("*TCombobox*Listbox.selectBackground", "#45475a")
        self.option_add("*TCombobox*Listbox.selectForeground", "#ffffff")
        self.option_add("*TCombobox*Listbox.font", (self.ui_font, 10))

        # Dynamic timer progress bar themes
        for name, bar_color in [
            ("Purple.Horizontal.TProgressbar", "#cba6f7"),
            ("Amber.Horizontal.TProgressbar", "#fab387"),
            ("Red.Horizontal.TProgressbar", "#f38ba8"),
        ]:
            style.configure(
                name,
                troughcolor="#11111b",
                background=bar_color,
                bordercolor="#11111b",
                lightcolor=bar_color,
                darkcolor=bar_color,
                thickness=10,
            )

    def _build_status_bar(self) -> None:
        self.status_var = tk.StringVar(
            value="Shortcuts: Ctrl+1..4 Switch Tabs | Space Start/Pause | L Lap | R Reset"
        )
        status = tk.Label(
            self,
            textvariable=self.status_var,
            font=(self.ui_font, 8),
            bg="#181825",
            fg="#7f849c",
            anchor="w",
        )
        status.pack(fill="x", padx=14, pady=(0, 8))

    def _bind_global_shortcuts(self) -> None:
        self.bind("<Control-Key-1>", lambda _: self.notebook.select(0))
        self.bind("<Control-Key-2>", lambda _: self.notebook.select(1))
        self.bind("<Control-Key-3>", lambda _: self.notebook.select(2))
        self.bind("<Control-Key-4>", lambda _: self.notebook.select(3))
        self.bind("<space>", self._on_space_key)
        self.bind("<Key-l>", self._on_lap_key)
        self.bind("<Key-L>", self._on_lap_key)
        self.bind("<Key-r>", self._on_reset_key)
        self.bind("<Key-R>", self._on_reset_key)
        self.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed)

    def _on_tab_changed(self, _event=None) -> None:
        idx = self.notebook.index("current")
        if idx == 0:
            self.calc_entry.focus_set()
        elif idx == 3:
            self.conv_from_entry.focus_set()

    def _is_text_input_focused(self) -> bool:
        focused = self.focus_get()
        return isinstance(focused, (tk.Entry, tk.Spinbox))

    def _on_space_key(self, _event=None) -> str | None:
        if self._is_text_input_focused():
            return None
        tab = self.notebook.index("current")
        if tab == 1:
            self._sw_toggle()
            return "break"
        if tab == 2:
            self._tm_toggle()
            return "break"
        return None

    def _on_lap_key(self, _event=None) -> str | None:
        if self._is_text_input_focused():
            return None
        if self.notebook.index("current") == 1:
            self._sw_record_lap()
            return "break"
        return None

    def _on_reset_key(self, _event=None) -> str | None:
        if self._is_text_input_focused():
            return None
        tab = self.notebook.index("current")
        if tab == 1:
            self._sw_reset()
            return "break"
        if tab == 2:
            self._tm_reset()
            return "break"
        return None

    # =========================================================================
    # 1. SCIENTIFIC CALCULATOR MODULE
    # =========================================================================
    def _build_calculator(self) -> None:
        self.calc_var = tk.StringVar(value="")
        self.preview_var = tk.StringVar(value="")
        self.mem_indicator_var = tk.StringVar(value="")
        self.deg_mode = True
        self.inv_mode = False
        self.last_answer = "0"
        self.memory_value = 0.0
        self.calc_history: list[tuple[str, str]] = []

        self.calc_var.trace_add("write", lambda *_: self._update_live_preview())

        disp_box = tk.Frame(self.calc_tab, bg="#11111b", padx=12, pady=8)
        disp_box.pack(fill="x", padx=12, pady=(12, 8))

        badge_row = tk.Frame(disp_box, bg="#11111b")
        badge_row.pack(fill="x")

        self.mode_badge = tk.Label(
            badge_row,
            text="DEG",
            font=(self.mono_font, 8, "bold"),
            bg="#313244",
            fg="#cba6f7",
            padx=6,
            pady=1,
        )
        self.mode_badge.pack(side="left")

        self.mem_badge = tk.Label(
            badge_row,
            textvariable=self.mem_indicator_var,
            font=(self.mono_font, 8, "bold"),
            bg="#11111b",
            fg="#f9e2af",
            padx=8,
        )
        self.mem_badge.pack(side="left")

        tk.Button(
            badge_row,
            text="Copy",
            font=(self.ui_font, 8, "bold"),
            bg="#313244",
            fg="#cdd6f4",
            relief="flat",
            padx=8,
            pady=1,
            cursor="hand2",
            command=self._copy_calc_result,
        ).pack(side="right")

        self.calc_entry = tk.Entry(
            disp_box,
            textvariable=self.calc_var,
            font=(self.mono_font, 19, "bold"),
            justify="right",
            bg="#11111b",
            fg="#a6e3a1",
            insertbackground="#cdd6f4",
            relief="flat",
            bd=4,
        )
        self.calc_entry.pack(fill="x", pady=(4, 0))
        self.calc_entry.bind("<Return>", lambda _: self._calc_evaluate())
        self.calc_entry.bind("<KP_Enter>", lambda _: self._calc_evaluate())
        self.calc_entry.bind("<Escape>", lambda _: self._on_calc_button("C"))

        tk.Label(
            disp_box,
            textvariable=self.preview_var,
            font=(self.mono_font, 11),
            bg="#11111b",
            fg="#89b4fa",
            anchor="e",
        ).pack(fill="x", pady=(2, 0))

        # Memory & mode strip
        mem_frame = tk.Frame(self.calc_tab, bg="#1e1e2e")
        mem_frame.pack(fill="x", padx=12, pady=(0, 6))

        for btn_text in ["DEG", "INV", "MC", "MR", "M+", "M-"]:
            b = tk.Button(
                mem_frame,
                text=btn_text,
                font=(self.ui_font, 9, "bold"),
                bg="#313244",
                fg="#cba6f7" if btn_text in {"DEG", "INV"} else "#f9e2af",
                activebackground="#45475a",
                activeforeground="#ffffff",
                relief="flat",
                pady=4,
                cursor="hand2",
                command=lambda ch=btn_text: self._on_calc_button(ch),
            )
            b.pack(side="left", expand=True, fill="x", padx=2)
            if btn_text == "DEG":
                self.angle_btn = b
            elif btn_text == "INV":
                self.inv_btn = b

        # Scientific + numeric keypad
        btn_frame = tk.Frame(self.calc_tab, bg="#1e1e2e")
        btn_frame.pack(fill="both", expand=True, padx=12, pady=(0, 8))

        self.sci_buttons: dict[str, tk.Button] = {}
        layout = [
            [("sin", 1), ("cos", 1), ("tan", 1), ("√", 1), ("^", 1)],
            [("ln", 1), ("log", 1), ("!", 1), ("π", 1), ("e", 1)],
            [("C", 1), ("(", 1), (")", 1), ("⌫", 1), ("÷", 1)],
            [("7", 1), ("8", 1), ("9", 1), ("EE", 1), ("×", 1)],
            [("4", 1), ("5", 1), ("6", 1), ("Ans", 1), ("-", 1)],
            [("1", 1), ("2", 1), ("3", 1), ("%", 1), ("+", 1)],
            [("0", 2), (".", 1), ("=", 2)],
        ]

        sci_tokens = {"sin", "cos", "tan", "√", "ln", "log", "!", "^", "π", "e"}
        op_tokens = {"÷", "×", "-", "+", "%", "(", ")", "Ans", "EE"}

        for r_idx, row in enumerate(layout):
            btn_frame.rowconfigure(r_idx, weight=1)
            col_cursor = 0
            for label, colspan in row:
                for c in range(col_cursor, col_cursor + colspan):
                    btn_frame.columnconfigure(c, weight=1)

                if label == "=":
                    bg_color, fg_color = "#a6e3a1", "#11111b"
                elif label in {"C", "⌫"}:
                    bg_color, fg_color = "#f38ba8", "#11111b"
                elif label in sci_tokens:
                    bg_color, fg_color = "#2a2b3d", "#fab387"
                elif label in op_tokens:
                    bg_color, fg_color = "#313244", "#89b4fa"
                else:
                    bg_color, fg_color = "#282a36", "#cdd6f4"

                btn = tk.Button(
                    btn_frame,
                    text=label,
                    font=(self.ui_font, 11, "bold"),
                    bg=bg_color,
                    fg=fg_color,
                    activebackground="#585b70",
                    activeforeground="#ffffff",
                    relief="flat",
                    cursor="hand2",
                    command=lambda ch=label: self._on_calc_button(ch),
                )
                btn.grid(
                    row=r_idx,
                    column=col_cursor,
                    columnspan=colspan,
                    sticky="nsew",
                    padx=2,
                    pady=2,
                )
                self.sci_buttons[label] = btn
                col_cursor += colspan

        # Calculation History Tape
        hist_header = tk.Frame(self.calc_tab, bg="#1e1e2e")
        hist_header.pack(fill="x", padx=12, pady=(2, 2))

        tk.Label(
            hist_header,
            text="History Tape (click item to reuse)",
            font=(self.ui_font, 8, "bold"),
            bg="#1e1e2e",
            fg="#a6adc8",
        ).pack(side="left")

        tk.Button(
            hist_header,
            text="Clear History",
            font=(self.ui_font, 8),
            bg="#313244",
            fg="#cdd6f4",
            relief="flat",
            padx=6,
            pady=1,
            cursor="hand2",
            command=self._clear_calc_history,
        ).pack(side="right")

        hist_frame = tk.Frame(self.calc_tab, bg="#1e1e2e", height=85)
        hist_frame.pack(fill="x", padx=12, pady=(0, 10))
        hist_frame.pack_propagate(False)

        hist_scroll = tk.Scrollbar(hist_frame)
        hist_scroll.pack(side="right", fill="y")

        self.calc_history_box = tk.Listbox(
            hist_frame,
            font=(self.mono_font, 9),
            bg="#11111b",
            fg="#bac2de",
            selectbackground="#45475a",
            relief="flat",
            yscrollcommand=hist_scroll.set,
        )
        self.calc_history_box.pack(side="left", fill="both", expand=True)
        hist_scroll.config(command=self.calc_history_box.yview)
        self.calc_history_box.bind("<<ListboxSelect>>", self._on_history_select)

    @staticmethod
    def _format_number(val: float | int, force_scientific: bool = False) -> str:
        if isinstance(val, float) and abs(val) < 1e-13:
            return "0"
        if force_scientific:
            return f"{float(val):.8e}".replace("e+0", "e").replace("e-0", "e-")
        if isinstance(val, float) and val.is_integer() and abs(val) < 1e15:
            return str(int(val))
        if isinstance(val, float):
            if abs(val) >= 1e13 or (0 < abs(val) < 1e-6):
                return f"{val:.8e}".replace("e+0", "e").replace("e-0", "e-")
            return f"{val:.10f}".rstrip("0").rstrip(".")
        return str(val)

    def _update_live_preview(self) -> None:
        expr = self.calc_var.get().strip()
        if not expr or expr in {"Error", "Domain Error"}:
            self.preview_var.set("")
            return
        try:
            res = SafeCalculatorEngine.evaluate(expr, deg_mode=self.deg_mode)
            formatted = self._format_number(res)
            if formatted != expr:
                self.preview_var.set(f"= {formatted}")
            else:
                self.preview_var.set("")
        except Exception:
            self.preview_var.set("")

    def _toggle_angle_mode(self) -> None:
        self.deg_mode = not self.deg_mode
        mode_str = "DEG" if self.deg_mode else "RAD"
        color = "#cba6f7" if self.deg_mode else "#89b4fa"
        self.angle_btn.config(text=mode_str, fg=color)
        self.mode_badge.config(text=mode_str, fg=color)
        self._update_live_preview()

    def _toggle_inv_mode(self) -> None:
        self.inv_mode = not self.inv_mode
        if self.inv_mode:
            self.inv_btn.config(bg="#fab387", fg="#11111b")
            swaps = {"sin": "asin", "cos": "acos", "tan": "atan", "√": "∛", "ln": "e^", "log": "10^"}
        else:
            self.inv_btn.config(bg="#313244", fg="#cba6f7")
            swaps = {"sin": "sin", "cos": "cos", "tan": "tan", "√": "√", "ln": "ln", "log": "log"}

        for base_key, display_label in swaps.items():
            self.sci_buttons[base_key].config(text=display_label)

    def _update_mem_badge(self) -> None:
        if abs(self.memory_value) < 1e-12:
            self.memory_value = 0.0
            self.mem_indicator_var.set("")
        else:
            self.mem_indicator_var.set(f"M = {self._format_number(self.memory_value)}")

    def _on_calc_button(self, char: str) -> None:
        if char == "DEG":
            self._toggle_angle_mode()
            return
        if char == "INV":
            self._toggle_inv_mode()
            return

        if char in self.sci_buttons:
            char = self.sci_buttons[char].cget("text")

        current = self.calc_var.get()
        if current in {"Error", "Domain Error"}:
            current = ""

        if char == "MC":
            self.memory_value = 0.0
            self._update_mem_badge()
            return
        if char == "MR":
            self.calc_var.set(current + self._format_number(self.memory_value))
            return
        if char in {"M+", "M-"}:
            try:
                val = float(SafeCalculatorEngine.evaluate(current or self.last_answer, self.deg_mode))
                self.memory_value += val if char == "M+" else -val
                self._update_mem_badge()
            except Exception:
                self.status_var.set("Cannot store invalid expression in memory.")
            return

        if char == "C":
            self.calc_var.set("")
            self.preview_var.set("")
        elif char == "⌫":
            self.calc_var.set(current[:-1])
        elif char == "=":
            self._calc_evaluate()
        elif char == "Ans":
            self.calc_var.set(current + self.last_answer)
        elif char == "EE":
            self.calc_var.set(current + "e")
        elif char in {"sin", "cos", "tan", "asin", "acos", "atan", "log", "ln", "√", "∛"}:
            self.calc_var.set(current + f"{char}(")
        else:
            self.calc_var.set(current + char)

        self.calc_entry.icursor(tk.END)

    def _calc_evaluate(self) -> None:
        expr = self.calc_var.get().strip()
        if not expr:
            return
        try:
            result = SafeCalculatorEngine.evaluate(expr, deg_mode=self.deg_mode)
            formatted = self._format_number(result)
            self.last_answer = formatted

            if expr != formatted:
                self.calc_history.insert(0, (expr, formatted))
                self.calc_history_box.insert(0, f"{expr}  =  {formatted}")

            self.calc_var.set(formatted)
            self.calc_entry.icursor(tk.END)
            self.preview_var.set("")
        except ZeroDivisionError:
            messagebox.showerror("Math Error", "Division by zero is undefined.")
            self.calc_var.set("Error")
        except ValueError as exc:
            messagebox.showerror("Domain / Syntax Error", str(exc))
            self.calc_var.set("Domain Error")
        except Exception:
            self.calc_var.set("Error")

    def _on_history_select(self, _event=None) -> None:
        sel = self.calc_history_box.curselection()
        if not sel:
            return
        _expr, res = self.calc_history[sel[0]]
        current = self.calc_var.get()
        if current in {"Error", "Domain Error"}:
            current = ""
        self.calc_var.set(current + res)
        self.calc_entry.focus_set()
        self.calc_entry.icursor(tk.END)

    def _clear_calc_history(self) -> None:
        self.calc_history.clear()
        self.calc_history_box.delete(0, tk.END)

    def _copy_calc_result(self) -> None:
        text = self.calc_var.get().strip()
        if text:
            self.clipboard_clear()
            self.clipboard_append(text)
            self.status_var.set(f"Copied '{text}' to clipboard.")

    # =========================================================================
    # 2. STOPWATCH MODULE
    # =========================================================================
    def _build_stopwatch(self) -> None:
        self.sw_running = False
        self.sw_start_time = 0.0
        self.sw_accumulated = 0.0
        self.sw_last_lap = 0.0
        self.sw_after_id: str | None = None
        self.sw_laps: list[tuple[int, float, float, str]] = []

        disp_panel = tk.Frame(self.stopwatch_tab, bg="#11111b", pady=16)
        disp_panel.pack(fill="x", padx=14, pady=(16, 12))

        self.sw_display = tk.Label(
            disp_panel,
            text="00:00:00.00",
            font=(self.mono_font, 30, "bold"),
            bg="#11111b",
            fg="#89b4fa",
        )
        self.sw_display.pack()

        self.sw_current_lap_var = tk.StringVar(value="Current Lap: 00:00:00.00")
        tk.Label(
            disp_panel,
            textvariable=self.sw_current_lap_var,
            font=(self.mono_font, 10),
            bg="#11111b",
            fg="#a6adc8",
        ).pack(pady=(4, 0))

        controls = tk.Frame(self.stopwatch_tab, bg="#1e1e2e")
        controls.pack(fill="x", padx=14, pady=(0, 10))

        self.sw_start_btn = tk.Button(
            controls,
            text="Start",
            font=(self.ui_font, 10, "bold"),
            bg="#a6e3a1",
            fg="#11111b",
            relief="flat",
            pady=8,
            cursor="hand2",
            command=self._sw_toggle,
        )
        self.sw_start_btn.pack(side="left", expand=True, fill="x", padx=3)

        self.sw_lap_btn = tk.Button(
            controls,
            text="Lap",
            font=(self.ui_font, 10, "bold"),
            bg="#313244",
            fg="#cdd6f4",
            relief="flat",
            pady=8,
            cursor="hand2",
            state="disabled",
            command=self._sw_record_lap,
        )
        self.sw_lap_btn.pack(side="left", expand=True, fill="x", padx=3)

        self.sw_reset_btn = tk.Button(
            controls,
            text="Reset",
            font=(self.ui_font, 10, "bold"),
            bg="#f38ba8",
            fg="#11111b",
            relief="flat",
            pady=8,
            cursor="hand2",
            command=self._sw_reset,
        )
        self.sw_reset_btn.pack(side="left", expand=True, fill="x", padx=3)

        self.sw_export_btn = tk.Button(
            controls,
            text="Export CSV",
            font=(self.ui_font, 10, "bold"),
            bg="#313244",
            fg="#f9e2af",
            relief="flat",
            pady=8,
            cursor="hand2",
            state="disabled",
            command=self._sw_export_csv,
        )
        self.sw_export_btn.pack(side="left", expand=True, fill="x", padx=3)

        self.sw_stats_var = tk.StringVar(value="Laps: 0   |   Fastest: --:--.--   |   Avg: --:--.--")
        tk.Label(
            self.stopwatch_tab,
            textvariable=self.sw_stats_var,
            font=(self.mono_font, 9, "bold"),
            bg="#282a36",
            fg="#cdd6f4",
            pady=6,
        ).pack(fill="x", padx=14, pady=(0, 8))

        lap_frame = tk.Frame(self.stopwatch_tab, bg="#1e1e2e")
        lap_frame.pack(fill="both", expand=True, padx=14, pady=(0, 14))

        scrollbar = tk.Scrollbar(lap_frame)
        scrollbar.pack(side="right", fill="y")

        self.lap_listbox = tk.Listbox(
            lap_frame,
            font=(self.mono_font, 10),
            bg="#11111b",
            fg="#cdd6f4",
            selectbackground="#45475a",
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
            self.sw_start_btn.config(text="Pause", bg="#fab387")
            self.sw_lap_btn.config(state="normal")
            self._sw_tick()
        else:
            self.sw_running = False
            if self.sw_after_id:
                self.after_cancel(self.sw_after_id)
                self.sw_after_id = None
            self.sw_accumulated += time.perf_counter() - self.sw_start_time
            self.sw_start_btn.config(text="Resume", bg="#a6e3a1")
            self.sw_lap_btn.config(state="disabled")

    def _sw_tick(self) -> None:
        if not self.sw_running:
            return
        total = self.sw_accumulated + (time.perf_counter() - self.sw_start_time)
        current_split = total - self.sw_last_lap
        self.sw_display.config(text=self._format_stopwatch(total))
        self.sw_current_lap_var.set(f"Current Lap: {self._format_stopwatch(current_split)}")
        self.sw_after_id = self.after(20, self._sw_tick)

    def _sw_record_lap(self) -> None:
        if not self.sw_running:
            return
        total = self.sw_accumulated + (time.perf_counter() - self.sw_start_time)
        split = total - self.sw_last_lap
        self.sw_last_lap = total
        lap_num = len(self.sw_laps) + 1
        timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        self.sw_laps.append((lap_num, split, total, timestamp))
        self.sw_export_btn.config(state="normal")
        self._refresh_lap_display()

    def _refresh_lap_display(self) -> None:
        self.lap_listbox.delete(0, tk.END)
        if not self.sw_laps:
            self.sw_stats_var.set("Laps: 0   |   Fastest: --:--.--   |   Avg: --:--.--")
            return

        splits = [lap[1] for lap in self.sw_laps]
        min_split = min(splits)
        max_split = max(splits)
        avg_split = sum(splits) / len(splits)

        self.sw_stats_var.set(
            f"Laps: {len(self.sw_laps)}  |  "
            f"Best: {self._format_stopwatch(min_split)[3:]}  |  "
            f"Avg: {self._format_stopwatch(avg_split)[3:]}"
        )

        for idx, (lap_num, split, total, _ts) in enumerate(reversed(self.sw_laps)):
            tag = ""
            fg = "#cdd6f4"
            if len(self.sw_laps) >= 2:
                if abs(split - min_split) < 1e-9:
                    tag = " [FASTEST]"
                    fg = "#a6e3a1"
                elif abs(split - max_split) < 1e-9:
                    tag = " [SLOWEST]"
                    fg = "#f38ba8"

            line = (
                f"Lap {lap_num:02d} | Split: {self._format_stopwatch(split)} | "
                f"Total: {self._format_stopwatch(total)}{tag}"
            )
            self.lap_listbox.insert(tk.END, line)
            self.lap_listbox.itemconfig(idx, fg=fg)

    def _sw_reset(self) -> None:
        self.sw_running = False
        if self.sw_after_id:
            self.after_cancel(self.sw_after_id)
            self.sw_after_id = None
        self.sw_accumulated = 0.0
        self.sw_last_lap = 0.0
        self.sw_laps.clear()
        self.sw_display.config(text="00:00:00.00")
        self.sw_current_lap_var.set("Current Lap: 00:00:00.00")
        self.sw_start_btn.config(text="Start", bg="#a6e3a1")
        self.sw_lap_btn.config(state="disabled")
        self.sw_export_btn.config(state="disabled")
        self._refresh_lap_display()

    def _sw_export_csv(self) -> None:
        if not self.sw_laps:
            return
        filepath = filedialog.asksaveasfilename(
            defaultextension=".csv",
            filetypes=[("CSV files", "*.csv"), ("All files", "*.*")],
            initialfile=f"stopwatch_laps_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv",
            title="Export Stopwatch Laps",
        )
        if not filepath:
            return
        with open(filepath, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow(
                ["Lap", "Split Formatted", "Split Seconds", "Total Formatted", "Total Seconds", "Timestamp"]
            )
            for lap_num, split, total, ts in self.sw_laps:
                writer.writerow(
                    [
                        lap_num,
                        self._format_stopwatch(split),
                        f"{split:.4f}",
                        self._format_stopwatch(total),
                        f"{total:.4f}",
                        ts,
                    ]
                )
        self.status_var.set(f"Exported {len(self.sw_laps)} laps to {filepath}")

    # =========================================================================
    # 3. COUNTDOWN TIMER MODULE
    # =========================================================================
    def _build_timer(self) -> None:
        self.tm_running = False
        self.tm_total_duration = 60.0
        self.tm_remaining = 0.0
        self.tm_end_time = 0.0
        self.tm_after_id: str | None = None
        self.tm_repeat_var = tk.BooleanVar(value=False)

        label_row = tk.Frame(self.timer_tab, bg="#1e1e2e")
        label_row.pack(fill="x", padx=16, pady=(14, 8))

        ttk.Label(label_row, text="Timer Label:").pack(side="left", padx=(0, 8))
        self.tm_label_var = tk.StringVar(value="Focus / Process Timer")
        tk.Entry(
            label_row,
            textvariable=self.tm_label_var,
            font=(self.ui_font, 10),
            bg="#11111b",
            fg="#cdd6f4",
            insertbackground="#cdd6f4",
            relief="flat",
            bd=5,
        ).pack(side="left", fill="x", expand=True)

        disp_card = tk.Frame(self.timer_tab, bg="#11111b", padx=16, pady=18)
        disp_card.pack(fill="x", padx=16, pady=(0, 14))

        self.tm_display = tk.Label(
            disp_card,
            text="00:01:00",
            font=(self.mono_font, 34, "bold"),
            bg="#11111b",
            fg="#cba6f7",
        )
        self.tm_display.pack(pady=(0, 12))

        self.tm_progress = ttk.Progressbar(
            disp_card,
            orient="horizontal",
            mode="determinate",
            maximum=1000,
            value=1000,
            style="Purple.Horizontal.TProgressbar",
        )
        self.tm_progress.pack(fill="x")

        input_frame = tk.Frame(self.timer_tab, bg="#1e1e2e")
        input_frame.pack(pady=6)

        self.hr_var = tk.StringVar(value="0")
        self.min_var = tk.StringVar(value="1")
        self.sec_var = tk.StringVar(value="0")

        for col, (label_text, var, max_val) in enumerate(
            [("Hours", self.hr_var, 99), ("Minutes", self.min_var, 59), ("Seconds", self.sec_var, 59)]
        ):
            ttk.Label(input_frame, text=label_text).grid(row=0, column=col, padx=12, pady=(0, 4))
            spin = tk.Spinbox(
                input_frame,
                from_=0,
                to=max_val,
                textvariable=var,
                width=5,
                font=(self.mono_font, 14, "bold"),
                justify="center",
                bg="#11111b",
                fg="#cdd6f4",
                buttonbackground="#313244",
                relief="flat",
                command=self._tm_sync_preview,
            )
            spin.grid(row=1, column=col, padx=12)
            spin.bind("<KeyRelease>", lambda _: self._tm_sync_preview())

        preset_frame = tk.Frame(self.timer_tab, bg="#1e1e2e")
        preset_frame.pack(pady=12)

        for label, secs in [("1m", 60), ("5m", 300), ("15m", 900), ("25m", 1500)]:
            tk.Button(
                preset_frame,
                text=label,
                font=(self.ui_font, 9, "bold"),
                bg="#313244",
                fg="#cdd6f4",
                relief="flat",
                padx=10,
                pady=5,
                cursor="hand2",
                command=lambda s=secs: self._tm_apply_preset(s),
            ).pack(side="left", padx=4)

        for label, add_secs in [("+30s", 30), ("+1m", 60)]:
            tk.Button(
                preset_frame,
                text=label,
                font=(self.ui_font, 9, "bold"),
                bg="#2a2b3d",
                fg="#89b4fa",
                relief="flat",
                padx=10,
                pady=5,
                cursor="hand2",
                command=lambda s=add_secs: self._tm_add_seconds(s),
            ).pack(side="left", padx=4)

        ttk.Checkbutton(
            self.timer_tab,
            text="Auto-repeat interval when countdown finishes",
            variable=self.tm_repeat_var,
        ).pack(pady=(0, 10))

        btn_frame = tk.Frame(self.timer_tab, bg="#1e1e2e")
        btn_frame.pack(fill="x", padx=16, pady=6)

        self.tm_start_btn = tk.Button(
            btn_frame,
            text="Start",
            font=(self.ui_font, 11, "bold"),
            bg="#a6e3a1",
            fg="#11111b",
            relief="flat",
            pady=9,
            cursor="hand2",
            command=self._tm_toggle,
        )
        self.tm_start_btn.pack(side="left", expand=True, fill="x", padx=5)

        self.tm_reset_btn = tk.Button(
            btn_frame,
            text="Reset",
            font=(self.ui_font, 11, "bold"),
            bg="#f38ba8",
            fg="#11111b",
            relief="flat",
            pady=9,
            cursor="hand2",
            command=self._tm_reset,
        )
        self.tm_reset_btn.pack(side="left", expand=True, fill="x", padx=5)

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
            self.tm_total_duration = max(1.0, float(total))
            self.tm_display.config(text=self._format_timer(total), fg="#cba6f7")
            self.tm_progress.config(value=1000, style="Purple.Horizontal.TProgressbar")

    def _tm_apply_preset(self, total_seconds: int) -> None:
        self._tm_reset()
        self.hr_var.set(str(total_seconds // 3600))
        self.min_var.set(str((total_seconds % 3600) // 60))
        self.sec_var.set(str(total_seconds % 60))
        self._tm_sync_preview()

    def _tm_add_seconds(self, extra: int) -> None:
        if self.tm_running:
            self.tm_end_time += extra
            self.tm_total_duration += extra
        elif self.tm_remaining > 0:
            self.tm_remaining += extra
            self.tm_total_duration += extra
            self.tm_display.config(text=self._format_timer(math.ceil(self.tm_remaining)))
        else:
            new_total = self._tm_read_inputs() + extra
            self._tm_apply_preset(new_total)

    def _tm_toggle(self) -> None:
        if not self.tm_running:
            if self.tm_remaining <= 0:
                total = self._tm_read_inputs()
                if total <= 0:
                    messagebox.showwarning("Invalid Duration", "Set a timer duration greater than zero.")
                    return
                self.tm_total_duration = float(total)
                self.tm_remaining = float(total)
            self.tm_running = True
            self.tm_end_time = time.perf_counter() + self.tm_remaining
            self.tm_start_btn.config(text="Pause", bg="#fab387")
            self._tm_tick()
        else:
            self.tm_running = False
            if self.tm_after_id:
                self.after_cancel(self.tm_after_id)
                self.tm_after_id = None
            self.tm_remaining = max(0.0, self.tm_end_time - time.perf_counter())
            self.tm_start_btn.config(text="Resume", bg="#a6e3a1")
            self.title(self.APP_TITLE)

    def _tm_tick(self) -> None:
        if not self.tm_running:
            return
        remaining = self.tm_end_time - time.perf_counter()
        if remaining <= 0:
            self._on_timer_complete()
            return

        secs_left = math.ceil(remaining)
        formatted = self._format_timer(secs_left)
        self.tm_display.config(text=formatted)
        self.title(f"[{formatted}] {self.APP_TITLE}")

        ratio = max(0.0, min(1.0, remaining / self.tm_total_duration))
        self.tm_progress.config(value=int(ratio * 1000))

        if secs_left <= 10:
            self.tm_display.config(fg="#f38ba8")
            self.tm_progress.config(style="Red.Horizontal.TProgressbar")
        elif ratio <= 0.25:
            self.tm_display.config(fg="#fab387")
            self.tm_progress.config(style="Amber.Horizontal.TProgressbar")
        else:
            self.tm_display.config(fg="#cba6f7")
            self.tm_progress.config(style="Purple.Horizontal.TProgressbar")

        self.tm_after_id = self.after(100, self._tm_tick)

    def _on_timer_complete(self) -> None:
        self.tm_running = False
        self.tm_remaining = 0.0
        self.tm_after_id = None
        self.tm_display.config(text="00:00:00", fg="#f38ba8")
        self.tm_progress.config(value=0, style="Red.Horizontal.TProgressbar")
        self.title(self.APP_TITLE)

        for delay_ms in (0, 300, 600):
            self.after(delay_ms, self.bell)
        self._flash_timer_banner(6)

        if self.tm_repeat_var.get():
            self.status_var.set(f"Completed '{self.tm_label_var.get()}' — auto-restarting interval.")
            self.tm_remaining = float(self._tm_read_inputs())
            self.tm_total_duration = max(1.0, self.tm_remaining)
            self.tm_running = True
            self.tm_end_time = time.perf_counter() + self.tm_remaining
            self._tm_tick()
        else:
            self.tm_start_btn.config(text="Start", bg="#a6e3a1")
            messagebox.showinfo(
                "Timer Complete",
                f"'{self.tm_label_var.get()}' has finished!",
            )
            self._tm_sync_preview()

    def _flash_timer_banner(self, toggles_left: int) -> None:
        if toggles_left <= 0:
            self.tm_display.config(bg="#11111b")
            return
        next_bg = "#f38ba8" if toggles_left % 2 == 0 else "#11111b"
        next_fg = "#11111b" if toggles_left % 2 == 0 else "#f38ba8"
        self.tm_display.config(bg=next_bg, fg=next_fg)
        self.after(180, lambda: self._flash_timer_banner(toggles_left - 1))

    def _tm_reset(self) -> None:
        self.tm_running = False
        if self.tm_after_id:
            self.after_cancel(self.tm_after_id)
            self.tm_after_id = None
        self.tm_remaining = 0.0
        self.tm_start_btn.config(text="Start", bg="#a6e3a1")
        self.tm_display.config(bg="#11111b", fg="#cba6f7")
        self.title(self.APP_TITLE)
        self._tm_sync_preview()

    # =========================================================================
    # 4. ENGINEERING UNIT CONVERTER MODULE
    # =========================================================================
    def _build_converter(self) -> None:
        self.conv_category = "Length"
        self.conv_input_var = tk.StringVar(value="100")
        self.conv_output_var = tk.StringVar(value="")
        self.conv_formula_var = tk.StringVar(value="")
        self.conv_sci_var = tk.BooleanVar(value=False)
        self.conv_all_rows: list[tuple[str, str]] = []

        # Domain selector grid (2 rows x 3 columns)
        cat_grid = tk.Frame(self.converter_tab, bg="#1e1e2e")
        cat_grid.pack(fill="x", padx=14, pady=(12, 10))

        self.cat_buttons: dict[str, tk.Button] = {}
        for idx, cat_name in enumerate(EngineeringUnitConverter.CATEGORIES):
            r, c = divmod(idx, 3)
            cat_grid.columnconfigure(c, weight=1)
            btn = tk.Button(
                cat_grid,
                text=cat_name,
                font=(self.ui_font, 9, "bold"),
                bg="#313244",
                fg="#cdd6f4",
                activebackground="#45475a",
                activeforeground="#ffffff",
                relief="flat",
                pady=6,
                cursor="hand2",
                command=lambda name=cat_name: self._conv_select_category(name),
            )
            btn.grid(row=r, column=c, sticky="ew", padx=3, pady=3)
            self.cat_buttons[cat_name] = btn

        # Primary conversion card
        card = tk.Frame(self.converter_tab, bg="#11111b", padx=14, pady=12)
        card.pack(fill="x", padx=14, pady=(0, 8))
        card.columnconfigure(0, weight=3)
        card.columnconfigure(1, weight=2)

        tk.Label(
            card,
            text="From (supports math expressions, e.g. 25.4*3):",
            font=(self.ui_font, 8, "bold"),
            bg="#11111b",
            fg="#a6adc8",
            anchor="w",
        ).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 4))

        self.conv_from_entry = tk.Entry(
            card,
            textvariable=self.conv_input_var,
            font=(self.mono_font, 15, "bold"),
            bg="#1e1e2e",
            fg="#89b4fa",
            insertbackground="#cdd6f4",
            relief="flat",
            bd=6,
        )
        self.conv_from_entry.grid(row=1, column=0, sticky="ew", padx=(0, 8))

        self.conv_from_combo = ttk.Combobox(
            card,
            state="readonly",
            style="Dark.TCombobox",
            font=(self.ui_font, 10),
        )
        self.conv_from_combo.grid(row=1, column=1, sticky="ew")

        # Mid-row: unit factor relation + swap button
        mid_row = tk.Frame(card, bg="#11111b")
        mid_row.grid(row=2, column=0, columnspan=2, sticky="ew", pady=8)

        tk.Label(
            mid_row,
            textvariable=self.conv_formula_var,
            font=(self.mono_font, 9),
            bg="#11111b",
            fg="#f9e2af",
            anchor="w",
        ).pack(side="left", fill="x", expand=True)

        tk.Button(
            mid_row,
            text="⇄ Swap Units",
            font=(self.ui_font, 9, "bold"),
            bg="#313244",
            fg="#cba6f7",
            relief="flat",
            padx=10,
            pady=3,
            cursor="hand2",
            command=self._conv_swap_units,
        ).pack(side="right")

        tk.Label(
            card,
            text="Converted Result:",
            font=(self.ui_font, 8, "bold"),
            bg="#11111b",
            fg="#a6adc8",
            anchor="w",
        ).grid(row=3, column=0, columnspan=2, sticky="w", pady=(0, 4))

        self.conv_to_entry = tk.Entry(
            card,
            textvariable=self.conv_output_var,
            font=(self.mono_font, 15, "bold"),
            state="readonly",
            readonlybackground="#1e1e2e",
            fg="#a6e3a1",
            relief="flat",
            bd=6,
        )
        self.conv_to_entry.grid(row=4, column=0, sticky="ew", padx=(0, 8))

        self.conv_to_combo = ttk.Combobox(
            card,
            state="readonly",
            style="Dark.TCombobox",
            font=(self.ui_font, 10),
        )
        self.conv_to_combo.grid(row=4, column=1, sticky="ew")

        # Utility action bar
        action_row = tk.Frame(self.converter_tab, bg="#1e1e2e")
        action_row.pack(fill="x", padx=14, pady=(0, 8))

        tk.Button(
            action_row,
            text="Copy Result",
            font=(self.ui_font, 9, "bold"),
            bg="#313244",
            fg="#a6e3a1",
            relief="flat",
            padx=10,
            pady=5,
            cursor="hand2",
            command=self._conv_copy_result,
        ).pack(side="left", padx=(0, 6))

        tk.Button(
            action_row,
            text="Send to Calculator",
            font=(self.ui_font, 9, "bold"),
            bg="#313244",
            fg="#89b4fa",
            relief="flat",
            padx=10,
            pady=5,
            cursor="hand2",
            command=self._conv_send_to_calc,
        ).pack(side="left", padx=(0, 6))

        ttk.Checkbutton(
            action_row,
            text="Scientific Notation",
            variable=self.conv_sci_var,
            command=self._conv_recalculate,
        ).pack(side="right")

        # Multi-unit live reference table
        ref_header = tk.Frame(self.converter_tab, bg="#1e1e2e")
        ref_header.pack(fill="x", padx=14, pady=(2, 2))

        tk.Label(
            ref_header,
            text="All Equivalents in Category (double-click row to set target & copy)",
            font=(self.ui_font, 8, "bold"),
            bg="#1e1e2e",
            fg="#a6adc8",
        ).pack(side="left")

        ref_frame = tk.Frame(self.converter_tab, bg="#1e1e2e")
        ref_frame.pack(fill="both", expand=True, padx=14, pady=(0, 12))

        ref_scroll = tk.Scrollbar(ref_frame)
        ref_scroll.pack(side="right", fill="y")

        self.conv_all_listbox = tk.Listbox(
            ref_frame,
            font=(self.mono_font, 10),
            bg="#11111b",
            fg="#cdd6f4",
            selectbackground="#45475a",
            relief="flat",
            yscrollcommand=ref_scroll.set,
        )
        self.conv_all_listbox.pack(side="left", fill="both", expand=True)
        ref_scroll.config(command=self.conv_all_listbox.yview)
        self.conv_all_listbox.bind("<Double-Button-1>", self._conv_on_row_double_click)

        # Bindings
        self.conv_input_var.trace_add("write", lambda *_: self._conv_recalculate())
        self.conv_from_combo.bind("<<ComboboxSelected>>", lambda _: self._conv_recalculate())
        self.conv_to_combo.bind("<<ComboboxSelected>>", lambda _: self._conv_recalculate())

        # Initialize default category
        self._conv_select_category("Length")

    def _conv_select_category(self, category: str) -> None:
        self.conv_category = category
        for name, btn in self.cat_buttons.items():
            if name == category:
                btn.config(bg="#89b4fa", fg="#11111b")
            else:
                btn.config(bg="#313244", fg="#cdd6f4")

        units = EngineeringUnitConverter.get_unit_names(category)
        default_from, default_to = EngineeringUnitConverter.DEFAULT_PAIRS[category]

        self.conv_from_combo["values"] = units
        self.conv_to_combo["values"] = units
        self.conv_from_combo.set(default_from)
        self.conv_to_combo.set(default_to)
        self._conv_recalculate()

    def _conv_swap_units(self) -> None:
        u_from = self.conv_from_combo.get()
        u_to = self.conv_to_combo.get()
        self.conv_from_combo.set(u_to)
        self.conv_to_combo.set(u_from)
        self._conv_recalculate()

    def _conv_recalculate(self) -> None:
        raw_text = self.conv_input_var.get().strip()
        from_unit = self.conv_from_combo.get()
        to_unit = self.conv_to_combo.get()

        if not from_unit or not to_unit:
            return

        self.conv_formula_var.set(
            EngineeringUnitConverter.describe_relation(self.conv_category, from_unit, to_unit)
        )

        if not raw_text:
            self.conv_output_var.set("")
            self.conv_all_listbox.delete(0, tk.END)
            self.conv_all_rows.clear()
            return

        try:
            # Allow arithmetic/scientific expressions in the input field
            val = float(SafeCalculatorEngine.evaluate(raw_text, deg_mode=self.deg_mode))
            if math.isnan(val) or math.isinf(val):
                raise ValueError("Out of range")
        except Exception:
            self.conv_output_var.set("Invalid input")
            return

        if self.conv_category == "Temperature":
            kelvin = EngineeringUnitConverter.to_kelvin(val, from_unit)
            if kelvin < 0:
                self.status_var.set("Warning: Temperature is below absolute zero (0 K).")

        sci_flag = self.conv_sci_var.get()
        converted = EngineeringUnitConverter.convert(self.conv_category, val, from_unit, to_unit)
        self.conv_output_var.set(self._format_number(converted, force_scientific=sci_flag))

        # Populate all unit equivalents in the reference list
        self.conv_all_listbox.delete(0, tk.END)
        self.conv_all_rows.clear()
        equivalents = EngineeringUnitConverter.convert_all(self.conv_category, val, from_unit)

        for idx, (u_name, sym, eq_val) in enumerate(equivalents):
            formatted_eq = self._format_number(eq_val, force_scientific=sci_flag)
            self.conv_all_rows.append((u_name, formatted_eq))
            marker = "▶ " if u_name == to_unit else "  "
            row_text = f"{marker}{u_name:<28} {formatted_eq} {sym}"
            self.conv_all_listbox.insert(tk.END, row_text)
            if u_name == to_unit:
                self.conv_all_listbox.itemconfig(idx, fg="#a6e3a1")
            elif u_name == from_unit:
                self.conv_all_listbox.itemconfig(idx, fg="#89b4fa")

    def _conv_on_row_double_click(self, _event=None) -> None:
        sel = self.conv_all_listbox.curselection()
        if not sel:
            return
        unit_name, formatted_val = self.conv_all_rows[sel[0]]
        self.conv_to_combo.set(unit_name)
        self._conv_recalculate()
        self.clipboard_clear()
        self.clipboard_append(formatted_val)
        self.status_var.set(f"Set target to {unit_name} and copied '{formatted_val}'.")

    def _conv_copy_result(self) -> None:
        res = self.conv_output_var.get().strip()
        if res and res != "Invalid input":
            self.clipboard_clear()
            self.clipboard_append(res)
            sym = EngineeringUnitConverter.get_symbol(
                self.conv_category, self.conv_to_combo.get()
            )
            self.status_var.set(f"Copied '{res} {sym}' to clipboard.")

    def _conv_send_to_calc(self) -> None:
        res = self.conv_output_var.get().strip()
        if not res or res == "Invalid input":
            return
        current = self.calc_var.get()
        if current in {"Error", "Domain Error"}:
            current = ""
        self.calc_var.set(current + res)
        self.notebook.select(0)
        self.calc_entry.focus_set()
        self.calc_entry.icursor(tk.END)
        self.status_var.set(f"Sent '{res}' to Scientific Calculator.")


if __name__ == "__main__":
    app = UtilitySuiteApp()
    app.mainloop()