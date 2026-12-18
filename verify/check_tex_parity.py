#!/usr/bin/env python3
"""
Exact string-rounding parity verifier parsing real LaTeX table cells in paper/main.tex
against 45-digit reference strings in verify/hp_reference.json (no loose tolerance:
enforces exact half-to-even rounding to the displayed decimal/scientific places)
and verifies on-disk SHA-256 digests of all Appendix A manifest artifacts.
Also enforces canonical branding (Lluis Eriksson, zero tilde), zero em/en dashes,
and single \\documentclass integrity.
"""
from __future__ import annotations

from decimal import Decimal, ROUND_HALF_EVEN
import hashlib
import json
import re
from pathlib import Path


def assert_exact_tex_rounding(cell: str, ref_str: str, ctx: str) -> None:
    """Assert that a LaTeX decimal or scientific cell equals the exact rounded value of ref_str."""
    s = cell.strip()
    val = Decimal(ref_str)

    m_sci = re.fullmatch(r"\$([0-9]+\.[0-9]+)\s*\\times\s*10\^\{(-?[0-9]+)\}\$", s)
    if m_sci:
        mant_tex, exp_tex = m_sci.group(1), int(m_sci.group(2))
        dec_places = len(mant_tex.split(".")[1])
        scaled = val * (Decimal(10) ** (-exp_tex))
        q = Decimal(10) ** (-dec_places)
        expected_mant = format(scaled.quantize(q, rounding=ROUND_HALF_EVEN), "f")
        assert mant_tex == expected_mant, (
            f"Exact scientific rounding mismatch at {ctx}: "
            f"tex={cell!r} vs expected=${expected_mant} \\times 10^{{{exp_tex}}}$ (ref={ref_str})"
        )
        return

    m_dec = re.fullmatch(r"([0-9]+\.[0-9]+)", s)
    if m_dec:
        num_tex = m_dec.group(1)
        dec_places = len(num_tex.split(".")[1])
        q = Decimal(10) ** (-dec_places)
        expected = format(val.quantize(q, rounding=ROUND_HALF_EVEN), "f")
        assert num_tex == expected, (
            f"Exact decimal rounding mismatch at {ctx}: "
            f"tex={num_tex!r} vs expected={expected!r} (ref={ref_str})"
        )
        return

    raise ValueError(f"Unparseable numeric LaTeX cell at {ctx}: {cell!r}")


def extract_table_body(tex: str, label: str) -> list[list[str]]:
    """Extract data rows (between midrule and bottomrule) of the table with given label."""
    idx = tex.find(f"\\label{{{label}}}")
    assert idx != -1, f"Table label {label} not found"
    end_idx = tex.find("\\end{table}", idx)
    assert end_idx != -1, f"Missing \\end{{table}} for {label}"
    block = tex[idx:end_idx]
    m_tab = re.search(r"\\midrule(.*?)\\bottomrule", block, flags=re.S)
    assert m_tab is not None, f"Missing midrule..bottomrule in {label}"
    body = m_tab.group(1)
    rows: list[list[str]] = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("\\midrule") or line.startswith("%"):
            continue
        if "\\\\" not in line:
            continue
        line = line.split("\\\\")[0].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def main() -> None:
    repo_root = Path(__file__).resolve().parents[1]
    tex_path = repo_root / "paper" / "main.tex"
    ref_path = repo_root / "verify" / "hp_reference.json"

    tex = tex_path.read_text(encoding="utf-8")
    ref = json.loads(ref_path.read_text(encoding="utf-8"))

    # 1. Single documentclass, canonical branding, zero prohibited dashes
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluis Eriksson" in tex, "Missing canonical author Lluis Eriksson"
    assert "Lluís" not in tex and r"Llu\'i" not in tex and r"Llu\'{\i}" not in tex, "Prohibited accented author found"
    for bad in ("--", "\u2014", "\u2013"):
        assert bad not in tex, f"Prohibited dash sequence {bad!r} found in paper/main.tex"

    # 2. Parse Table 1 (tab:benchmarks) and enforce EXACT rounded string equality on all 120 cells
    ref_t1 = {(r["m"], r["n"], r["l"]): r for r in ref["table1"]}
    t1_rows = extract_table_body(tex, "tab:benchmarks")
    assert len(t1_rows) == len(ref_t1) == 24, f"Expected 24 Table 1 rows, got {len(t1_rows)}"
    t1_cells_checked = 0
    for cells in t1_rows:
        assert len(cells) == 8, f"Expected 8 columns in Table 1, got {cells}"
        m, n, ell = int(cells[0]), int(cells[1]), int(cells[2])
        r = ref_t1[(m, n, ell)]
        for col_idx, key in [(3, "t_opt"), (4, "B_ub"), (5, "tilde_B"), (6, "gap"), (7, "ratio")]:
            assert_exact_tex_rounding(cells[col_idx], r[key], f"Table1({m},{n},{ell}).{key}")
            t1_cells_checked += 1

    # 3. Parse Table 2 (tab:las-table2) and enforce EXACT rounded string equality on all 9 numeric cells
    ref_t2 = {r["l"]: r for r in ref["las_table2"]}
    t2_rows = extract_table_body(tex, "tab:las-table2")
    assert len(t2_rows) == 3, f"Expected 3 rows in Table 2, got {len(t2_rows)}"
    t2_cells_checked = 0
    for cells in t2_rows:
        assert len(cells) == 6, f"Expected 6 columns in Table 2, got {cells}"
        ell = int(cells[0])
        r = ref_t2[ell]
        for col_idx, key in [(2, "B_23_exact"), (4, "tilde_B_23"), (5, "naive")]:
            assert_exact_tex_rounding(cells[col_idx], r[key], f"Table2(l={ell}).{key}")
            t2_cells_checked += 1

    # 4. Parse Table 4 (tab:repro-manifest) and verify on-disk SHA-256 prefixes
    m_rows = extract_table_body(tex, "tab:repro-manifest")
    assert len(m_rows) >= 10, f"Expected >=10 rows in manifest table, got {len(m_rows)}"
    hashes_checked = 0
    for cells in m_rows:
        rel_path = re.sub(r"\\texttt\{|\\nolinkurl\{|\}", "", cells[0]).replace(r"\_", "_").strip()
        hex_prefix = re.sub(r"\\texttt\{|\}", "", cells[1]).strip()
        full_path = repo_root / rel_path
        assert full_path.is_file(), f"Manifest file not found: {full_path}"
        actual = hashlib.sha256(full_path.read_bytes()).hexdigest()
        assert actual.startswith(hex_prefix), f"SHA-256 mismatch for {rel_path}: tex={hex_prefix} vs actual={actual[:32]}"
        hashes_checked += 1

    print(f"Table 1 EXACT rounding parity OK: {len(t1_rows)} rows, {t1_cells_checked} cells verified")
    print(f"Table 2 EXACT rounding parity OK: {len(t2_rows)} rows, {t2_cells_checked} cells verified")
    print(f"Manifest SHA-256 parity OK: {hashes_checked} files verified")
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
