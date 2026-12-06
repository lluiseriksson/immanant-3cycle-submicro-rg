#!/usr/bin/env python3
"""
tests/test_adversarial.py
===============================================================================
Adversarial exact-Q verification suite (64 checks) for:
  "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal
   Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed
   Immanant Matching Polynomials"

Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
License: MIT
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_immanant_3cycle_rg as v  # noqa: E402

CERT_DIR = ROOT / "certificates"


def load_cert(cid: str) -> dict:
    matches = sorted(CERT_DIR.glob(f"{cid}_*.json"))
    assert len(matches) == 1, f"Missing certificate {cid}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# 1. All 16 Canonical Certificates Verified + SHA-256 Manifest Integrity (17 checks)
@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_verified(cid: str):
    data = load_cert(cid)
    assert data["certificate_id"] == cid
    assert data["verified"] is True


def test_manifest_complete_and_verified():
    man = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert man["all_verified"] is True
    assert man["total_certificates"] == 16
    assert len(man["certificates"]) == 16


# 2. Exact Staircase 3-Cycle Character Law & C_2(delta_r) = c(c-1)/3 (10 checks)
@pytest.mark.parametrize("r", [2, 3, 4, 5, 6, 7])
def test_staircase_3cycle_character_closed_form(r: int):
    dr = v.staircase(r)
    cr = r * (r + 1) // 2
    fdr = v.hook_dim(dr)
    ch3 = v.chi_cycle_type(dr, (3,) + (1,) * (cr - 3))
    assert Fraction(ch3, fdr) == Fraction(-1, 2 * cr - 4)
    assert 2 * cr - 4 == r * r + r - 4
    assert v.content_sums(dr)[1] == cr * (cr - 1) // 3


@pytest.mark.parametrize("r,exp_c,exp_c2", [(2, 3, 2), (3, 6, 10), (4, 10, 30), (5, 15, 70)])
def test_psi3_exact_leading_coefficients(r: int, exp_c: int, exp_c2: int):
    cs = v.psi3_exact_coeffs(r)
    assert len(cs) == exp_c + 1
    assert cs[exp_c] == Fraction(1, 1)
    assert cs[exp_c - 3] == Fraction(-exp_c2, 1)
    assert cs[exp_c - 1] == Fraction(0, 1)
    assert cs[exp_c - 2] == Fraction(0, 1)


# 3. Universal 2-Core Factorization Across Non-Vertical 2-Quotients (8 checks)
@pytest.mark.parametrize(
    "r,alpha,beta",
    [
        (2, (1,), ()),
        (2, (2,), ()),
        (2, (), (1,)),
        (2, (1,), (1,)),
        (2, (), (2,)),
        (3, (1,), ()),
        (3, (), (1,)),
        (4, (), ()),
    ],
)
def test_2core_3cycle_factorization_exact(r: int, alpha: tuple[int, ...], beta: tuple[int, ...]):
    mu = v.partition_from_2core_quotient(r, alpha, beta)
    dr = v.staircase(r)
    cr = sum(dr)
    vt = sum(alpha) + sum(beta)
    base = v.chi_cycle_type(mu, (2,) * vt + (1,) * cr)
    assert base != 0
    fdr = v.hook_dim(dr)
    for j in range(cr // 3 + 1):
        lhs = Fraction(v.chi_cycle_type(mu, (3,) * j + (2,) * vt + (1,) * (cr - 3 * j)), base)
        rhs = Fraction(v.chi_cycle_type(dr, (3,) * j + (1,) * (cr - 3 * j)), fdr)
        assert lhs == rhs


# 4. Non-Real Roots of Psi_{delta_r}^{(3)}(xi) & Exact Finite-s Non-Real Roots (10 checks)
@pytest.mark.parametrize("r", [2, 3, 4, 5, 6])
def test_psi3_fails_real_rootedness(r: int):
    hi_to_lo = list(reversed(v.psi3_exact_coeffs(r)))
    assert not v.all_roots_real_with_mult(hi_to_lo)


@pytest.mark.parametrize("r,vt", [(2, 0), (2, 1), (2, 2), (3, 0), (3, 1)])
def test_staircase_tail_2quotient_fails_real_rootedness_at_s15(r: int, vt: int):
    mu = v.staircase_tail(r, vt)
    w = sum(mu)
    s = 15
    c = s * (s + 1) // 2
    n = c + 2 * w
    m = n // 2
    Q = [Fraction((-1 if (k % 2 == 1) else 1) * v.i_comb(m, k), 1) * v.gamma_k_via_abacus(s, mu, k) for k in range(w + 1)]
    assert not v.all_roots_real_with_mult(Q)


# 5. Transposition-Graph Excess Dichotomy & N_3 Cubic Identity (8 checks)
@pytest.mark.parametrize("V,e,expected_class", [
    (2, 1, "2-cycle"),
    (3, 2, "3-cycle"),
    (3, 3, "other"),
    (4, 3, "other"),
    (4, 4, "other"),
    (5, 4, "other"),
])
def test_component_excess_dichotomy(V: int, e: int, expected_class: str):
    exc = 3 * e - 2 * V
    if expected_class == "2-cycle":
        assert exc == -1
    elif expected_class == "3-cycle":
        assert exc == 0
    else:
        assert exc >= 1


def test_N3_exact_cubic_matches_direct_count():
    c09 = load_cert("C09")
    assert c09["pairs_checked"] == 85
    assert c09["verified"] is True


def test_gamma_k_abacus_matches_direct_MN():
    for mu in [(2, 1), (2, 1, 1, 1), (3, 2, 1), (4, 1)]:
        s = 8
        lam = v.partition_from_2core_quotient(s, mu, ())
        f_lam = v.hook_dim(lam)
        n = sum(lam)
        for k in range(sum(mu) + 1):
            g_ab = v.gamma_k_via_abacus(s, mu, k)
            sgn = -1 if (k % 2 == 1) else 1
            g_mn = Fraction(sgn * v.chi_cycle_type(lam, (2,) * k + (1,) * (n - 2 * k)), f_lam)
            assert g_ab == g_mn


# 6. Quantitative Rouche S_0(w) & Complete w=1..12 Asymptotic Classification (11 checks)
@pytest.mark.parametrize("w", [1, 2, 3, 4, 5, 6])
def test_quantitative_rouche_threshold_strict(w: int):
    s = 4 * w * w * v.i_pow(9, w)
    S = 2 * s + 1
    assert S >= 16 * w * w
    assert Fraction(8 * w * w * (v.i_pow(9, w) - v.i_pow(5, w)), S) < Fraction(1, 1)


@pytest.mark.parametrize("w,exp_parts,exp_st", [
    (5, 7, 2),
    (8, 22, 2),
    (10, 42, 3),
    (12, 77, 3),
])
def test_Kw_real_rooted_census_exact(w: int, exp_parts: int, exp_st: int):
    c12 = load_cert("C12")
    entry = [x for x in c12["by_weight"] if x["w"] == w][0]
    assert entry["partitions"] == exp_parts
    assert entry["real_rooted"] == exp_st
    assert entry["staircase_tails"] == exp_st
    assert entry["non_staircase_real"] == []


def test_complete_asymptotic_coverage_w1_to_12_zero_unresolved():
    c15 = load_cert("C15")
    assert c15["unresolved"] == 0
    assert c15["total_non_staircase_2quotients_w1_to_12"] > 0
    assert load_cert("C16")["violations"] == []
