#!/usr/bin/env python3
"""
Automated parity verifier parsing real LaTeX table cells in paper/main.tex
against verify/hp_reference.json and on-disk repository SHA-256 digests.
Also enforces branding (Lluis Eriksson, zero tilde), zero em/en dashes, and single documentclass.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def parse_tex_number(cell: str) -> tuple[mp.mpf, mp.mpf]:
    """Parse a LaTeX decimal or scientific cell and return (value, half_ulp_tolerance)."""
    s = cell.strip()
    m_sci = re.fullmatch(r"\$([0-9]+\.[0-9]+)\s*\\times\s*10\^\{(-?[0-9]+)\}\$", s)
    if m_sci:
        mant, exp = m_sci.group(1), int(m_sci.group(2))
        dec_places = len(mant.split(".")[1])
        val = mp.mpf(mant) * (mp.mpf(10) ** exp)
        tol = mp.mpf("0.55") * (mp.mpf(10) ** (exp - dec_places))
        return val, tol
    m_dec = re.fullmatch(r"([0-9]+\.[0-9]+)", s)
    if m_dec:
        num = m_dec.group(1)
        dec_places = len(num.split(".")[1])
        val = mp.mpf(num)
        tol = mp.mpf("0.55") * (mp.mpf(10) ** (-dec_places))
        return val, tol
    raise ValueError(f"Unparseable numeric LaTeX cell: {cell!r}")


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

    # 2. Parse Table 1 (tab:benchmarks) and compare every cell against hp_reference.json
    ref_t1 = {(r["m"], r["n"], r["l"]): r for r in ref["table1"]}
    t1_rows = extract_table_body(tex, "tab:benchmarks")
    assert len(t1_rows) >= 20, f"Too few Table 1 rows parsed: {len(t1_rows)}"
    t1_cells_checked = 0
    for cells in t1_rows:
        assert len(cells) == 8, f"Expected 8 columns in Table 1, got {cells}"
        m, n, ell = int(cells[0]), int(cells[1]), int(cells[2])
        assert (m, n, ell) in ref_t1, f"Row {(m, n, ell)} missing from hp_reference.json"
        r = ref_t1[(m, n, ell)]
        for col_idx, key in [(3, "t_opt"), (4, "B_ub"), (5, "tilde_B"), (6, "gap"), (7, "ratio")]:
            val, tol = parse_tex_number(cells[col_idx])
            expected = mp.mpf(r[key])
            diff = abs(val - expected)
            assert diff <= tol, f"Table 1 mismatch at {(m, n, ell)} {key}: tex={cells[col_idx]} vs ref={r[key]} (diff={diff}, tol={tol})"
            t1_cells_checked += 1

    # 3. Parse Table 2 (tab:las-table2) and compare against hp_reference.json
    ref_t2 = {r["l"]: r for r in ref["las_table2"]}
    t2_rows = extract_table_body(tex, "tab:las-table2")
    assert len(t2_rows) == 3, f"Expected 3 rows in Table 2, got {len(t2_rows)}"
    t2_cells_checked = 0
    for cells in t2_rows:
        assert len(cells) == 6, f"Expected 6 columns in Table 2, got {cells}"
        ell = int(cells[0])
        r = ref_t2[ell]
        for col_idx, key in [(2, "B_23_exact"), (4, "tilde_B_23"), (5, "naive")]:
            val, tol = parse_tex_number(cells[col_idx])
            expected = mp.mpf(r[key])
            diff = abs(val - expected)
            assert diff <= tol, f"Table 2 mismatch at l={ell} {key}: tex={cells[col_idx]} vs ref={r[key]}"
            t2_cells_checked += 1

    # 4. Parse Table 4 (tab:repro-manifest) and verify on-disk SHA-256 prefixes
    m_rows = extract_table_body(tex, "tab:repro-manifest")
    assert len(m_rows) >= 6, f"Expected >=6 rows in manifest table, got {len(m_rows)}"
    hashes_checked = 0
    for cells in m_rows:
        rel_path = re.sub(r"\\texttt\{|\}", "", cells[0]).replace(r"\_", "_").strip()
        hex_prefix = re.sub(r"\\texttt\{|\}", "", cells[1]).strip()
        full_path = repo_root / rel_path
        assert full_path.is_file(), f"Manifest file not found: {full_path}"
        actual = hashlib.sha256(full_path.read_bytes()).hexdigest()
        assert actual.startswith(hex_prefix), f"SHA-256 mismatch for {rel_path}: tex={hex_prefix} vs actual={actual[:32]}"
        hashes_checked += 1

    print(f"Table 1 parity OK: {len(t1_rows)} rows, {t1_cells_checked} cells verified")
    print(f"Table 2 parity OK: {len(t2_rows)} rows, {t2_cells_checked} cells verified")
    print(f"Manifest SHA-256 parity OK: {hashes_checked} files verified")
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
