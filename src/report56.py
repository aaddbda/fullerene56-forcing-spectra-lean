"""Aggregate and verify the exhaustive C20-C48 (5,6)-fullerene census CSVs.

Checks every isomer's perfect-matching count in census_20_40.csv and
spectra_42_48.csv against arbitrary-precision Kasteleyn Pfaffian counts
computed directly from buckygen planar_code output.
"""
from __future__ import annotations

import csv
import io
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from kasteleyn import kasteleyn_pm_count, read_buckygen_primals

ROOT = Path(__file__).resolve().parent.parent


def compile_buckygen(tmpdir: Path) -> Path:
    out = tmpdir / "buckygen"
    subprocess.run(
        ["gcc", "-O3", "-std=gnu89", "-w", str(ROOT / "src" / "third_party" / "buckygen.c"), "-o", str(out)],
        check=True,
    )
    return out


def load_rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as fh:
        return list(csv.DictReader(fh))


def build_summary_csv(buckygen_bin: Path) -> tuple[str, list[dict[str, str]]]:
    c20_40 = load_rows(ROOT / "results" / "census_20_40.csv")
    c42_48 = load_rows(ROOT / "results" / "spectra_42_48.csv")
    assert len(c20_40) == 92, len(c20_40)
    assert len(c42_48) == 449, len(c42_48)

    by_n: dict[int, list[dict[str, str]]] = {}
    for row in c20_40 + c42_48:
        n = int(row["n"])
        by_n.setdefault(n, []).append(row)

    gap_rows: list[dict[str, str]] = []
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(
        [
            "n",
            "isomers",
            "total_pms",
            "min_pm",
            "max_pm",
            "f_cont_all",
            "af_gap_isomers",
            "cf_gt_nu_count",
            "min_cf_minus_nu",
            "max_cf_minus_nu",
            "min_cf_minus_cl_fr",
            "max_cf_minus_cl_fr",
        ]
    )

    for n in sorted(by_n):
        rows = sorted(by_n[n], key=lambda r: int(r["id"]))
        primals = read_buckygen_primals(buckygen_bin, n, ipr=False)
        assert len(primals) == len(rows), (n, len(primals), len(rows))
        pms = []
        f_cont_all = 1
        af_gaps = 0
        cf_gt_nu = 0
        dnu_vals = []
        dclfr_vals = []
        for idx, row in enumerate(rows):
            assert int(row["id"]) == idx + 1
            pm_csv = int(row["pm"])
            pm_kast = kasteleyn_pm_count(primals[idx])
            assert pm_csv == pm_kast, f"PM mismatch at C{n}#{idx+1}: csv={pm_csv} kast={pm_kast}"
            pms.append(pm_csv)
            if int(row["f_cont"]) != 1:
                f_cont_all = 0
            if int(row["af_cont"]) != 1:
                af_gaps += 1
                gap_rows.append(row)
            cf = int(row["cf"])
            nu = int(row["nu_fr"])
            if cf >= 0 and nu >= 0:
                dnu = cf - nu
                dnu_vals.append(dnu)
                if dnu > 0:
                    cf_gt_nu += 1
                dclfr_vals.append(cf - int(row["Cl"]) - int(row["Fr"]))

        writer.writerow(
            [
                n,
                len(rows),
                sum(pms),
                min(pms),
                max(pms),
                f_cont_all,
                af_gaps,
                cf_gt_nu if dnu_vals else -1,
                min(dnu_vals) if dnu_vals else -1,
                max(dnu_vals) if dnu_vals else -1,
                min(dclfr_vals) if dclfr_vals else -1,
                max(dclfr_vals) if dclfr_vals else -1,
            ]
        )

    return buf.getvalue(), gap_rows


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--write"
    tmpdir = Path(tempfile.mkdtemp(prefix="t9_rep_"))
    try:
        bucky = compile_buckygen(tmpdir)
        summary_text, gap_rows = build_summary_csv(bucky)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    out_path = ROOT / "results" / "summary_20_48.csv"
    if mode == "--write":
        out_path.write_text(summary_text)
    elif mode == "--check":
        assert out_path.read_text() == summary_text, "summary_20_48.csv mismatch"
    else:
        raise SystemExit("usage: report56.py [--write|--check]")

    print(f"Verified Kasteleyn PM counts on all 541 isomers (C20-C48).")
    print(f"Anti-forcing gap isomers in C20-C48: {len(gap_rows)}")
    for r in gap_rows:
        print(
            f"  C{r['n']}#{r['id']}: e55={r['e55']} pm={r['pm']} "
            f"f=[{r['f_min']},{r['f_max']}] af=[{r['af_min']},{r['af_max']}] gaps={r['af_gaps']}"
        )
    print(f"report56: PASS ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
