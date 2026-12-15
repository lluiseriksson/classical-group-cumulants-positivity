#!/usr/bin/env python3
"""Layer 3 pytest suite (-W error) for Cycle #51."""

from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as zf  # noqa: E402
import hp_certify as hp  # noqa: E402


def test_zero_float_ast_strict() -> None:
    tup = zf.audit_zero_float_ast(REPO_ROOT / "src" / "verify_zero_float.py")
    assert tup == (0, 0, 0)


def test_zero_float_bit_exact_regeneration(tmp_path: Path) -> None:
    out_file = tmp_path / "zero_float.json"
    proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "src" / "verify_zero_float.py"), "--out", str(out_file)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "PASS" in proc.stdout
    expected = (REPO_ROOT / "certificates" / "zero_float_certificates.json").read_text(encoding="utf-8")
    actual = out_file.read_text(encoding="utf-8")
    assert actual == expected


def test_theorem_1_exact_catalan_and_baryon_cumulants() -> None:
    # Verify O(1..4) Catalan numbers -2, -5, -14, -42
    for N, expected_cat in [(1, 2), (2, 5), (3, 14), (4, 42)]:
        ks = zf.exact_cumulants(zf.series_Z_ON(N, 2 * N + 2))
        assert ks[2] == Fraction(1)
        assert all(ks[j] == 0 for j in range(3, 2 * N + 2))
        assert ks[2 * N + 2] == Fraction(-expected_cat)

    # Verify SO(3..6) kappa_N = +1, kappa_{N+2} = -(N+1)
    for N in [3, 4, 5, 6]:
        ks = zf.exact_cumulants(zf.series_Z_SON(N, N + 2))
        assert ks[N] == Fraction(1)
        assert ks[N + 2] == Fraction(-(N + 1))

    # Verify SU(3..6) kappa_N = +2^{1-N}, kappa_{N+2} = -(N+2)/2^{N+1}
    for N in [3, 4, 5, 6]:
        ks = zf.exact_cumulants(zf.series_Z_SUN(N, N + 2))
        assert ks[N] == Fraction(1, 2 ** (N - 1))
        assert ks[N + 2] == -Fraction(N + 2, 2 ** (N + 1))


def test_theorem_2_toda_and_verblunsky_certificates() -> None:
    data = json.loads((REPO_ROOT / "certificates" / "hp_interval_certificates.json").read_text(encoding="utf-8"))
    un_block = data["certified_iv_enclosures"]["theorem_2_un_verblunsky_and_ceiling"]
    for N in [1, 2, 3, 4]:
        pts = un_block[f"U({N})"]
        assert len(pts) == 4
        for pt in pts:
            assert pt["certified_chain_k2_lt_u_over_b_lt_half"] is True
            assert pt["certified_rN_prime_pos"] is True
            assert mp.mpf(pt["kappa_2"][1]) < mp.mpf(pt["u_over_beta"][0])
            assert mp.mpf(pt["u_over_beta"][1]) < mp.mpf("0.5")
            assert mp.mpf(pt["r_N_prime"][0]) > 0


def test_theorem_2c_dual_group_sum_law() -> None:
    data = json.loads((REPO_ROOT / "certificates" / "hp_interval_certificates.json").read_text(encoding="utf-8"))
    dual = data["certified_iv_enclosures"]["theorem_2c_dual_group_sum_law"]
    for key, rec in dual.items():
        assert rec["certified_SO_gt_1_and_Sp_lt_1_and_sum_lt_2"] is True
        assert mp.mpf(rec["kappa_2_SO"][0]) > 1
        assert mp.mpf(rec["kappa_2_Sp"][1]) < 1
        assert mp.mpf(rec["four_kappa_2_U"][1]) < 2


def test_theorem_3_krawczyk_off_axis_zeros() -> None:
    data = json.loads((REPO_ROOT / "certificates" / "hp_interval_certificates.json").read_text(encoding="utf-8"))
    zeros = data["certified_iv_enclosures"]["theorem_3c_krawczyk_off_axis_zeros"]
    for g in ["U(2)", "O(2)", "SO(4)", "Sp(2)"]:
        rec = zeros[g]
        assert rec["strictly_in_first_quadrant"] is True
        assert rec["krawczyk_contraction_certified"] is True
        assert mp.mpf(rec["re_interval"][0]) > mp.mpf("0.5")
        assert mp.mpf(rec["im_interval"][0]) > mp.mpf("1.0")


def test_hp_certify_bit_exact_regeneration(tmp_path: Path) -> None:
    out_file = tmp_path / "hp.json"
    subprocess.run(
        [sys.executable, str(REPO_ROOT / "src" / "hp_certify.py"), "--out", str(out_file)],
        capture_output=True,
        text=True,
        check=True,
    )
    expected = (REPO_ROOT / "certificates" / "hp_interval_certificates.json").read_text(encoding="utf-8")
    actual = out_file.read_text(encoding="utf-8")
    assert actual == expected


def test_theorem_3_sp2_and_so4_imaginary_positivity_grid() -> None:
    """Independent mpmath check that U(2), O(2), SO(4), Sp(2) remain strictly positive on i*[0, 25]."""
    mp.mp.dps = 35
    for k in range(0, 126):
        r = mp.mpf(k) / 5
        assert mp.re(hp.mp_Z_UN(2, 1j * r)) > 0
        assert mp.re(hp.mp_Z_ON(2, 1j * r)) > 0
        assert mp.re(hp.mp_Z_SO_even(2, 1j * r)) > 0
        assert mp.re(hp.mp_Z_Spn(2, 1j * r)) > 0
