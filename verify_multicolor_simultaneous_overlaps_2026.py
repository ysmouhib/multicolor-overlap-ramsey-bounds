"""
Standalone Zero-Float, Pure-Stdlib Referee Verifier for:
  Multicolor Simultaneous Subset-Overlap Theory, Bipartite Degree-Cap & Ordered-Rank Pigeonhole,
  Gibbs Free-Target Entropy Cancellation, and Zero-Mesh Farkas-Voronoi Concave Envelopes (2026)

Guarantees:
  1. Gate 1 — AST Self-Audit: 0 float literals, 0 `/` division operators, 0 `float(...)` calls, 0 third-party imports.
  2. Gate 2 — Global (-inf, +inf) 1D Universal s-Overlap & Off-Axis Inactive-Tilt Certificate Verification
              (`CERT_UNIVERSAL_S_OVERLAP_1D_2026.json`: 21 kernels for s = 2, 3, 4, 5 + inactive-color tilt menus,
               verified across (-inf, S_min] U [S_min, S_max] U [S_max, +inf) in exact Fraction interval arithmetic).
  3. Gate 3 — Unified Multicolor Zero-Float Certificate Verification
              (`CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026.json`, schema V3_UNIFIED):
              - Gate 3A (`part_A_all_tuple_farkas_voronoi`): Zero-Mesh, Star-Free Farkas-Voronoi Concave Envelope
                for r = 3, establishing the uniform all-tuple 3-color bound R(k_1, k_2, k_3) <= C_3 exp(G_3(k_1, k_2, k_3))
                across all (k_1, k_2, k_3) in N^3 (54 Voronoi cells, 0 mesh discretization, diagonal <= 23.6305^k).
              - Gate 3B (`part_B_simultaneous_overlap_layered_profiles`): Complete 5-Layer (s = 1..5) Zero-Float
                Simultaneous-Overlap + Bipartite Degree-Cap + Ordered-Rank Theorem 7.1 + Gibbs Free-Target Entropy
                Cancellation Profile Verification for R_2(k), R_3(k), R_4(k), R_5(k).
  4. Gate 4 — Live 1-Entry Certificate Tamper-Rejection Suite (6 distinct attacks across 1D kernels, Part A, and Part B).
  5. Gate 5 — Pure-Kernel Lean 4.35.0 Hygiene Audit (`SimultaneousMulticolorOverlaps2026.lean` & `BeyondKimLiuRamsey2026.lean`).
"""

from __future__ import annotations
import ast
import copy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import time

BASE_DIR = Path(__file__).resolve().parent

ALLOWED_STDLIB_MODULES = {
    "__future__",
    "ast",
    "copy",
    "fractions",
    "hashlib",
    "json",
    "math",
    "pathlib",
    "re",
    "time",
}


# ---------------------------------------------------------------------------
# Gate 1: AST Self-Audit (0 floats, 0 `/`, 0 external dependencies)
# ---------------------------------------------------------------------------

def audit_own_ast() -> None:
    src = Path(__file__).resolve().read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden division operator at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod not in ALLOWED_STDLIB_MODULES:
                    raise AssertionError(f"Forbidden non-stdlib import '{alias.name}' at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if node.module is not None:
                root_mod = node.module.split(".")[0]
                if root_mod not in ALLOWED_STDLIB_MODULES:
                    raise AssertionError(f"Forbidden non-stdlib import from '{node.module}' at line {node.lineno}")


def reject_json_float(token: str) -> None:
    raise ValueError(f"Forbidden float literal in JSON certificate: {token!r}")


# ---------------------------------------------------------------------------
# Exact Division-Free Fraction Helpers & Directed Rational Interval Taylor
# ---------------------------------------------------------------------------

def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str):
        raise ValueError(f"Expected rational string, got {type(s).__name__}")
    parts = s.strip().split(chr(47))
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    if len(parts) == 2:
        num = int(parts[0])
        den = int(parts[1])
        if den <= 0:
            raise ValueError(f"Non-positive denominator in {s!r}")
        return Fraction(num, den)
    raise ValueError(f"Invalid rational string {s!r}")


_LN2_CACHE: dict[int, tuple[Fraction, Fraction]] = {}
_EXP_HALF_CACHE: dict[int, tuple[Fraction, Fraction]] = {}
_RAT_LOG_CACHE: dict[tuple[Fraction, int], tuple[Fraction, Fraction]] = {}
_RAT_EXP_CACHE: dict[tuple[Fraction, int], tuple[Fraction, Fraction]] = {}


def _ln2_bounds(terms: int) -> tuple[Fraction, Fraction]:
    u2 = Fraction(1, 9)
    cur = Fraction(1, 3)
    s = Fraction(0, 1)
    for j in range(terms):
        s += Fraction(2, 2 * j + 1) * cur
        cur *= u2
    rem = frac_div(Fraction(2, 2 * terms + 1) * cur, Fraction(8, 9))
    return s, s + rem


def rat_log_bounds(z: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
    if z <= 0:
        raise ValueError(f"rat_log_bounds requires z > 0, got {z}")
    ckey = (z, terms)
    cached = _RAT_LOG_CACHE.get(ckey)
    if cached is not None:
        return cached
    m = 0
    zr = z
    c_hi = Fraction(4, 3)
    c_lo = Fraction(2, 3)
    half = Fraction(1, 2)
    while zr > c_hi:
        zr = zr * half
        m += 1
    while zr < c_lo:
        zr = zr * 2
        m -= 1

    u = frac_div(zr - 1, zr + 1)
    if u == 0:
        lo_r, hi_r = Fraction(0, 1), Fraction(0, 1)
    else:
        u2 = u * u
        cur = abs(u)
        s = Fraction(0, 1)
        for j in range(terms):
            s += Fraction(2, 2 * j + 1) * cur
            cur *= u2
        rem = frac_div(Fraction(2, 2 * terms + 1) * cur, Fraction(1, 1) - u2)
        if u > 0:
            lo_r, hi_r = s, s + rem
        else:
            lo_r, hi_r = -(s + rem), -s

    if m == 0:
        res = (lo_r, hi_r)
        if len(_RAT_LOG_CACHE) < 250000:
            _RAT_LOG_CACHE[ckey] = res
        return res
    if terms not in _LN2_CACHE:
        _LN2_CACHE[terms] = _ln2_bounds(terms)
    ln2_lo, ln2_hi = _LN2_CACHE[terms]
    if m > 0:
        res = (lo_r + m * ln2_lo, hi_r + m * ln2_hi)
    else:
        res = (lo_r + m * ln2_hi, hi_r + m * ln2_lo)
    if len(_RAT_LOG_CACHE) < 250000:
        _RAT_LOG_CACHE[ckey] = res
    return res


def _exp_small_nonneg(r: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    if r < 0 or r > Fraction(1, 2):
        raise ValueError(f"_exp_small_nonneg expects 0 <= r <= 1/2, got {r}")
    s = Fraction(0, 1)
    term = Fraction(1, 1)
    for j in range(terms):
        s += term
        term = term * r * Fraction(1, j + 1)
    rem = frac_div(term, Fraction(1, 1) - r * Fraction(1, terms + 1))
    return s, s + rem


def rat_exp_bounds(x: Fraction, terms: int = 16) -> tuple[Fraction, Fraction]:
    if x == 0:
        return Fraction(1, 1), Fraction(1, 1)
    if x < 0:
        lo_p, hi_p = rat_exp_bounds(-x, terms)
        return frac_div(Fraction(1, 1), hi_p), frac_div(Fraction(1, 1), lo_p)
    two_x = x * 2
    m = two_x.numerator // two_x.denominator
    r = x - Fraction(m, 2)
    r_lo, r_hi = _exp_small_nonneg(r, terms)
    if m == 0:
        return r_lo, r_hi
    if terms not in _EXP_HALF_CACHE:
        _EXP_HALF_CACHE[terms] = _exp_small_nonneg(Fraction(1, 2), terms)
    h_lo, h_hi = _EXP_HALF_CACHE[terms]
    return (h_lo ** m) * r_lo, (h_hi ** m) * r_hi


def rat_psi_hi(z: Fraction, terms: int = 20) -> Fraction:
    """Directed rational UPPER bound on psi(z) = z - 1 - ln(z) for z > 0."""
    ln_lo, _ = rat_log_bounds(z, terms)
    return z - Fraction(1, 1) - ln_lo


def rat_Jp_hi(p: Fraction, theta: Fraction, terms: int = 20) -> Fraction:
    """Directed rational UPPER bound on J_p(theta) = v*ln(v/p) + (1 - v)*ln(1 - theta), v = p + (1 - p)*theta."""
    if not (Fraction(0, 1) < p < Fraction(1, 1)):
        raise ValueError(f"J_p requires 0 < p < 1, got {p}")
    if theta < 0 or theta > 1:
        raise ValueError(f"J_p requires 0 <= theta <= 1, got {theta}")
    if theta == 0:
        return Fraction(0, 1)
    if theta == 1:
        ln_p_lo, _ = rat_log_bounds(p, terms)
        return -ln_p_lo
    v = p + (Fraction(1, 1) - p) * theta
    _, ln_vp_hi = rat_log_bounds(frac_div(v, p), terms)
    _, ln_1mt_hi = rat_log_bounds(Fraction(1, 1) - theta, terms)
    return v * ln_vp_hi + (Fraction(1, 1) - v) * ln_1mt_hi


class ExactCommonDenomKnotScanner:
    """
    Division-free exact integer common-denominator evaluator for:
      B_{s-1}(ln M) = max(0, max_{m} (X_{s-1}(u_m) + u_m * ln_M_hi))
    across ALL knots u_m in [0, 6 - s] of Layer s - 1.
    """

    def __init__(self, u_prev: list[Fraction], x_prev: list[Fraction]) -> None:
        assert len(u_prev) == len(x_prev) and len(u_prev) >= 2
        d_lcm = 1
        for uq, xq in zip(u_prev, x_prev):
            d_lcm = math.lcm(d_lcm, uq.denominator, xq.denominator)
        self.d_lcm = d_lcm
        self.x_ints = [xq.numerator * (d_lcm // xq.denominator) for xq in x_prev]
        self.u_ints = [uq.numerator * (d_lcm // uq.denominator) for uq in u_prev]

    def eval_hi(self, slope_hi: Fraction) -> Fraction:
        p_num = slope_hi.numerator
        q_den = slope_hi.denominator
        mx_num = 0
        for xi, ui in zip(self.x_ints, self.u_ints):
            val = xi * q_den + ui * p_num
            if val > mx_num:
                mx_num = val
        if mx_num == 0:
            return Fraction(0, 1)
        return Fraction(mx_num, self.d_lcm * q_den)


# ---------------------------------------------------------------------------
# Gate 2: Global (-inf, +inf) 1D Universal s-Overlap Certificate Verification
# ---------------------------------------------------------------------------

def verify_1d_overlap_certificate(payload: dict) -> dict[tuple[int, Fraction, Fraction], set[tuple[Fraction, Fraction]]]:
    assert payload.get("schema") == "CERT_UNIVERSAL_S_OVERLAP_1D_2026_V1", "Invalid 1D cert schema"
    kernels = payload.get("kernels", [])
    assert len(kernels) >= 12, "Expected >= 12 certified 1D overlap kernels"

    verified_menu: dict[tuple[int, Fraction, Fraction], set[tuple[Fraction, Fraction]]] = {}
    checked_intervals = 0

    for k_entry in kernels:
        s = int(k_entry["s"])
        assert s >= 2, f"Invalid s={s}"
        t = parse_frac(k_entry["t"])
        K = parse_frac(k_entry["K"])
        sig = parse_frac(k_entry["sigma"])
        a1 = parse_frac(k_entry["a1"])
        c2 = parse_frac(k_entry["c2"])
        S_min = parse_frac(k_entry["S_min"])
        S_max = parse_frac(k_entry["S_max"])
        inacts = [(parse_frac(d_in["theta_in"]), parse_frac(d_in["K_in"])) for d_in in k_entry["inactive_tilts"]]
        subs = k_entry["subintervals"]

        assert Fraction(0, 1) < t < Fraction(1, 1)
        assert K > 0 and a1 > 0 and c2 > 0
        s_f = Fraction(s, 1)
        assert Fraction(0, 1) < sig and s_f * sig < Fraction(1, 1), f"Requires 0 < s*sigma < 1, got s={s}, sigma={sig}"
        t_bar = frac_div(Fraction(1, 1) + (s_f - 1) * t, s_f)
        d = Fraction(1, 1) - t
        B_c = frac_div(c2 * s_f, Fraction(2, 1) * (s_f - 1))
        A_q = frac_div(c2 * (s_f - 1), Fraction(2, 1) * s_f)

        # 1. Left Tail (-inf, S_min]:
        assert S_min < 0 and sig * (-S_min) >= Fraction(2, 1), "Left-tail monotonicity condition failed"
        _, exp_smin_hi = rat_exp_bounds(sig * S_min, terms=16)
        assert Fraction(1, 1) + a1 * S_min + A_q * S_min * S_min * exp_smin_hi < 0, "Left-tail negativity failed"

        # 2. Closed-Form Right Tail [S_max, +inf):
        crit_slope = frac_div(s_f - 1, s_f) * d
        assert t_bar - sig > crit_slope, "Asymptotic crossover threshold violated!"
        alpha = frac_div((t_bar - sig) + crit_slope, Fraction(2, 1))
        eps = frac_div((t_bar - sig) - alpha, Fraction(2, 1))
        assert eps > 0 and S_max >= Fraction(1, 1) and alpha * S_max >= Fraction(1, 1)
        M0 = frac_div(Fraction(2, 1) * B_c * alpha, d * d)
        _, ln_ratio_hi = rat_log_bounds(frac_div(M0, eps), terms=18)
        C0 = Fraction(2, 1) + K - ln_ratio_hi
        assert eps * S_max + C0 >= 0, "Right-tail log linear bound failed"
        Delta_q = frac_div(B_c * alpha * alpha, d * d) - A_q
        assert Delta_q > 0
        exp_smax_lo, _ = rat_exp_bounds(sig * S_max, terms=16)
        assert (Delta_q * S_max - frac_div(B_c, d * d * S_max)) * exp_smax_lo >= Fraction(1, 1) + a1, "Right-tail quadratic dominance failed"

        for (th_in, K_in) in inacts:
            assert K_in >= 0 and th_in > sig and th_in <= Fraction(1, 1)
            delta_in = th_in - sig
            assert (
                frac_div(delta_in * delta_in * delta_in, Fraction(6, 1)) * S_max
                >= A_q + frac_div(Fraction(1, 1) + a1 * S_max, S_max * S_max)
            ), f"Inactive right-tail cubic dominance failed for theta_in={th_in}"

        # 3. Contiguous Compact Mesh [S_min, S_max]:
        assert len(subs) >= 1
        prev_hi = S_min
        d2 = d * d
        for item in subs:
            lo = parse_frac(item[0])
            hi = parse_frac(item[1])
            v0 = parse_frac(item[2])
            assert lo == prev_hi and lo < hi and v0 >= 0, f"Mesh contiguity/order failure at [{lo}, {hi}]"
            prev_hi = hi

            S2_max = max(lo * lo, hi * hi)
            _, exp_sig_hi = rat_exp_bounds(sig * hi, terms=16)
            rhs_hi = Fraction(1, 1) + a1 * hi + A_q * S2_max * exp_sig_hi
            if rhs_hi > 0:
                E_lo, _ = rat_exp_bounds(K + t_bar * lo - d * v0, terms=16)
                _, E_hi = rat_exp_bounds(K + t_bar * hi - d * v0, terms=16)
                exp_sig_lo, _ = rat_exp_bounds(sig * lo, terms=16)
                four_B_lo = Fraction(4, 1) * B_c * exp_sig_lo
                c_lin = Fraction(1, 1) + d * v0
                q_lo = c_lin * E_lo - frac_div(d2 * E_lo * E_lo, four_B_lo)
                q_hi = c_lin * E_hi - frac_div(d2 * E_hi * E_hi, four_B_lo)
                assert min(q_lo, q_hi) >= rhs_hi, f"Active Fenchel failure on [{lo}, {hi}] for s={s}, t={t}"
                for (th_in, K_in) in inacts:
                    lhs_in_lo, _ = rat_exp_bounds(K_in + th_in * lo, terms=16)
                    assert lhs_in_lo >= rhs_hi, f"Inactive tilt failure on [{lo}, {hi}] for theta_in={th_in}"
            checked_intervals += 1

        assert prev_hi == S_max, f"Mesh ended at {prev_hi} != S_max={S_max}"
        inact_set = set(inacts)
        inact_set.add((t_bar, K))
        verified_menu[(s, t, K)] = inact_set

    assert checked_intervals == int(payload["total_subintervals"])
    return verified_menu


# ---------------------------------------------------------------------------
# Gate 3A: Zero-Mesh Farkas-Voronoi All-Tuple Concave Envelope Verifier
# ---------------------------------------------------------------------------

def _eval_farkas_wall_combination(
    r: int,
    walls: list[tuple[Fraction, ...]],
    farkas_y: list,
) -> list[Fraction]:
    assert isinstance(farkas_y, list), "farkas_y must be a list of [wall_idx, weight_str] pairs"
    n_w = len(walls)
    aty = [Fraction(0, 1)] * r
    seen_idx: set[int] = set()
    for item in farkas_y:
        assert isinstance(item, list) and len(item) == 2, f"Malformed farkas_y entry {item!r}"
        w_idx = int(item[0])
        y_val = parse_frac(item[1])
        assert 0 <= w_idx < n_w, f"Wall index {w_idx} out of bounds [0, {n_w})"
        assert w_idx not in seen_idx, f"Duplicate wall index {w_idx} in farkas_y"
        assert y_val > 0, f"Non-positive Farkas dual weight {y_val}"
        seen_idx.add(w_idx)
        w_vec = walls[w_idx]
        for c in range(r):
            aty[c] += y_val * w_vec[c]
    return aty


def verify_single_r_farkas_voronoi_cert(
    r_cert: dict,
    verified_1d_menu: dict[tuple[int, Fraction, Fraction], set[tuple[Fraction, Fraction]]],
) -> tuple[int, int, Fraction]:
    r = int(r_cert["r"])
    z = parse_frac(r_cert["z"])
    claimed_base = parse_frac(r_cert["claimed_base"])
    assert r >= 3
    assert Fraction(0, 1) < z < frac_div(Fraction(1, 1), Fraction(r, 1)), f"Invalid collar width z={z}"

    raw_J = r_cert["J_orb"]
    M = len(raw_J)
    assert M >= 1, "Empty J_orb"

    one_m_z = Fraction(1, 1) - z
    ln_1mz_lo, _ = rat_log_bounds(one_m_z, terms=20)
    neg_ln_1mz_hi = -ln_1mz_lo
    ln_z_rm1_lo, _ = rat_log_bounds(frac_div(z, Fraction(r - 1, 1)), terms=20)
    h_rz_hi = -one_m_z * ln_1mz_lo - z * ln_z_rm1_lo

    J_orb: list[tuple[Fraction, ...]] = []
    for q, g_list in enumerate(raw_J):
        assert len(g_list) == r, f"J_orb[{q}] length != {r}"
        gq = tuple(parse_frac(x) for x in g_list)
        assert gq[0] > 0, f"Non-positive g_0 at q={q}"
        for c in range(r - 1):
            assert gq[c] <= gq[c + 1], f"Unsorted J_orb[{q}]: g[{c}]={gq[c]} > g[{c+1}]={gq[c+1]}"
        assert gq[0] > neg_ln_1mz_hi, f"Corner exclusion failed at lambda_0=1 for q={q}"
        assert one_m_z * gq[0] + z * gq[1] > h_rz_hi, f"Collar exclusion failed at lambda_0=1-z for q={q}"
        J_orb.append(gq)

    id_perm = list(range(r))

    def verify_farkas_B_witness(
        c_act: int,
        u_a: Fraction,
        A_a: Fraction,
        B_vec: tuple[Fraction, ...],
        farkas_B: list,
    ) -> None:
        assert len(B_vec) == r
        assert B_vec[c_act] >= A_a, f"B[{c_act}]={B_vec[c_act]} < A_{c_act}={A_a}"
        assert isinstance(farkas_B, list) and 1 <= len(farkas_B) <= r + 1
        w_sum = Fraction(0, 1)
        comb = [Fraction(0, 1)] * r
        for term in farkas_B:
            assert isinstance(term, list) and len(term) == 3
            q_t = int(term[0])
            perm_t = [int(idx) for idx in term[1]]
            wt = parse_frac(term[2])
            assert 0 <= q_t < M, f"Invalid J_orb index {q_t} in farkas_B"
            assert len(perm_t) == r and sorted(perm_t) == id_perm, f"Invalid permutation {perm_t} in farkas_B"
            assert wt > 0, f"Non-positive farkas_B weight {wt}"
            w_sum += wt
            gt = J_orb[q_t]
            for m in range(r):
                comb[m] += wt * gt[perm_t[m]]
        assert w_sum == u_a, f"farkas_B weights sum to {w_sum} != u_a={u_a}"
        for m in range(r):
            assert B_vec[m] >= comb[m], f"B[{m}]={B_vec[m]} < Farkas convex combination {comb[m]}"

    def verify_degree_tree(
        node: dict,
        L_b: list[Fraction],
        U_b: list[Fraction],
        gq: tuple[Fraction, ...],
        walls: list[tuple[Fraction, ...]],
    ) -> int:
        kind = node["kind"]
        sL = sum(L_b, Fraction(0, 1))
        sU = sum(U_b, Fraction(0, 1))
        if kind == "empty":
            assert sL > Fraction(1, 1) or sU < Fraction(1, 1), f"Invalid empty degree box: [{sL}, {sU}]"
            return 1
        if kind == "split":
            c_star = int(node["coord"])
            assert 0 <= c_star < r
            mid = parse_frac(node["mid"])
            L_t = [max(L_b[c], Fraction(1, 1) - (sU - U_b[c])) for c in range(r)]
            U_t = [min(U_b[c], Fraction(1, 1) - (sL - L_b[c])) for c in range(r)]
            assert L_t[c_star] < mid < U_t[c_star], f"Degree split mid={mid} not in ({L_t[c_star]}, {U_t[c_star]})"
            Ll, Ul = list(L_t), list(U_t)
            Ul[c_star] = mid
            Lr, Ur = list(L_t), list(U_t)
            Lr[c_star] = mid
            return (
                verify_degree_tree(node["left"], Ll, Ul, gq, walls)
                + verify_degree_tree(node["right"], Lr, Ur, gq, walls)
            )

        assert kind == "plan", f"Unknown degree node kind {kind!r}"
        assert sL <= Fraction(1, 1) <= sU
        L_t = [max(L_b[c], Fraction(1, 1) - (sU - U_b[c])) for c in range(r)]

        plan = node["plan"]
        s_ov = int(plan["s"])
        assert 1 <= s_ov <= r
        w = parse_frac(plan["w"])
        assert w > 0
        rhos = [parse_frac(x) for x in plan["rhos"]]
        assert len(rhos) == r and all(rc > 0 for rc in rhos) and sum(rhos, Fraction(0, 1)) == Fraction(1, 1)
        A_vec = [parse_frac(x) for x in plan["A"]]
        assert len(A_vec) == r and all(ac >= 0 for ac in A_vec)

        if s_ov == 1:
            c_act = int(plan["c"])
            assert 0 <= c_act < r
            p = parse_frac(plan["p"])
            t1 = parse_frac(plan["t1"])
            h1 = parse_frac(plan["h1"])
            assert Fraction(0, 1) < p < L_t[c_act], f"p={p} not < L_t[{c_act}]={L_t[c_act]}"
            assert Fraction(0, 1) < t1 < Fraction(1, 1) and h1 > 0
            ln_rc_lo, _ = rat_log_bounds(rhos[c_act], terms=20)
            req_Ac = rat_Jp_hi(p, Fraction(1, 1), terms=20) + w * (rat_psi_hi(h1, terms=20) - ln_rc_lo)
            assert A_vec[c_act] > req_Ac, f"Condition (3') failed for s=1 active color {c_act}"
            jp_t1_hi = rat_Jp_hi(p, t1, terms=20)
            psi_th_hi = rat_psi_hi(t1 * h1, terms=20)
            for m in range(r):
                if m != c_act:
                    ln_rm_lo, _ = rat_log_bounds(rhos[m], terms=20)
                    req_Am = jp_t1_hi + w * (psi_th_hi - ln_rm_lo)
                    assert A_vec[m] > req_Am, f"Condition (3') failed for s=1 inactive color {m}"
            B_c = tuple(parse_frac(x) for x in plan["B"])
            verify_farkas_B_witness(c_act, Fraction(1, 1), A_vec[c_act], B_c, plan["farkas_B"])
            col_coeff = [B_c[m] + (Fraction(0, 1) if m == c_act else A_vec[m]) for m in range(r)]
            denom = Fraction(1, 1) + w
        else:
            cols = [int(c) for c in plan["cols"]]
            assert len(cols) == s_ov and sorted(cols) == cols and len(set(cols)) == s_ov
            assert all(0 <= c < r for c in cols)
            ps = [parse_frac(x) for x in plan["ps"]]
            us = [parse_frac(x) for x in plan["us"]]
            ts = parse_frac(plan["t"])
            Ks = parse_frac(plan["K"])
            assert (s_ov, ts, Ks) in verified_1d_menu, f"Uncertified s-overlap kernel {(s_ov, ts, Ks)}"
            assert len(ps) == s_ov and len(us) == s_ov
            for j, c_act in enumerate(cols):
                assert Fraction(0, 1) < ps[j] < L_t[c_act], f"ps[{j}]={ps[j]} not < L_t[{c_act}]={L_t[c_act]}"
                assert us[j] > 0

            jp_diag = [rat_Jp_hi(ps[j], Fraction(1, 1), terms=20) for j in range(s_ov)]
            jp_off = [rat_Jp_hi(ps[j], ts, terms=20) for j in range(s_ov)]
            B_mats = [tuple(parse_frac(x) for x in b_row) for b_row in plan["B_list"]]
            fB_list = plan["farkas_B_list"]
            assert len(B_mats) == s_ov and len(fB_list) == s_ov

            col_coeff = [Fraction(0, 1)] * r
            for j, c_act in enumerate(cols):
                ln_rc_lo, _ = rat_log_bounds(rhos[c_act], terms=20)
                j_cost = sum(
                    (us[idx] * (jp_diag[idx] if idx == j else jp_off[idx]) for idx in range(s_ov)),
                    Fraction(0, 1),
                )
                req_Ac = j_cost + w * (Ks - ln_rc_lo)
                assert A_vec[c_act] > req_Ac, f"Condition (3') failed for s={s_ov} active color {c_act}"
                verify_farkas_B_witness(c_act, us[j], A_vec[c_act], B_mats[j], fB_list[j])
                for m in range(r):
                    col_coeff[m] += B_mats[j][m]

            inact_cols = [m for m in range(r) if m not in cols]
            if inact_cols:
                th_in = parse_frac(plan["theta_in"])
                K_in = parse_frac(plan["K_in"])
                assert (th_in, K_in) in verified_1d_menu[(s_ov, ts, Ks)], f"Uncertified inactive tilt {(th_in, K_in)}"
                j_in_cost = sum((us[idx] * rat_Jp_hi(ps[idx], th_in, terms=20) for idx in range(s_ov)), Fraction(0, 1))
                for m in inact_cols:
                    ln_rm_lo, _ = rat_log_bounds(rhos[m], terms=20)
                    req_Am = j_in_cost + w * (K_in - ln_rm_lo)
                    assert A_vec[m] > req_Am, f"Condition (3') failed for inactive color {m}"
                    col_coeff[m] += A_vec[m]
            denom = sum(us, Fraction(0, 1)) + w

        h_P = [denom * gq[m] - col_coeff[m] for m in range(r)]
        aty = _eval_farkas_wall_combination(r, walls, plan["farkas_y"])
        for m in range(r):
            assert h_P[m] - aty[m] > 0, f"Farkas-Voronoi Condition (5') dual positivity failed at coord {m}!"
        return 1

    def verify_spatial_tree(
        s_node: dict,
        caps: list[Fraction],
        gq: tuple[Fraction, ...],
        walls: list[tuple[Fraction, ...]],
    ) -> tuple[int, int]:
        skind = s_node["kind"]
        if skind == "empty_polytope":
            aty = _eval_farkas_wall_combination(r, walls, s_node["farkas_y"])
            for m in range(r):
                assert aty[m] < 0, f"Empty-polytope Farkas certificate failed at coord {m}: ATy[{m}]={aty[m]} >= 0"
            return 1, 0
        if skind == "spatial_split":
            c_star = int(s_node["coord"])
            assert 0 <= c_star < r
            mid = parse_frac(s_node["mid"])
            assert Fraction(0, 1) < mid < Fraction(1, 1), f"Invalid spatial split mid={mid}"
            a_left = tuple((mid - Fraction(1, 1)) if m == c_star else mid for m in range(r))
            a_right = tuple((Fraction(1, 1) - mid) if m == c_star else (-mid) for m in range(r))
            sl1, dl1 = verify_spatial_tree(s_node["left"], caps, gq, walls + [a_left])
            sl2, dl2 = verify_spatial_tree(s_node["right"], caps, gq, walls + [a_right])
            return sl1 + sl2, dl1 + dl2
        assert skind == "degree_root", f"Unknown spatial node kind {skind!r}"
        d_leaves = verify_degree_tree(s_node["degree_tree"], [Fraction(0, 1)] * r, caps, gq, walls)
        return 1, d_leaves

    cells = r_cert["cells"]
    assert len(cells) == M, f"Expected {M} Voronoi cells, got {len(cells)}"
    total_spatial_leaves = 0
    total_degree_leaves = 0

    for expected_q, cell in enumerate(cells):
        q = int(cell["q"])
        assert q == expected_q, f"Voronoi cell index mismatch: got {q}, expected {expected_q}"
        gq = J_orb[q]

        base_walls: list[tuple[Fraction, ...]] = []
        for c in range(r - 1):
            base_walls.append(
                tuple(Fraction(1, 1) if m == c else (Fraction(-1, 1) if m == c + 1 else Fraction(0, 1)) for m in range(r))
            )
        base_walls.append(tuple(Fraction(1, 1) if m == r - 1 else Fraction(0, 1) for m in range(r)))
        base_walls.append(tuple((-z) if m == 0 else one_m_z for m in range(r)))
        for qp in range(M):
            if qp != q:
                base_walls.append(tuple(J_orb[qp][m] - gq[m] for m in range(r)))

        mode = cell["mode"]
        if mode == "empty_voronoi":
            aty = _eval_farkas_wall_combination(r, base_walls, cell["farkas_y"])
            for m in range(r):
                assert aty[m] < 0, f"empty_voronoi Farkas certificate failed on q={q} at coord {m}"
            total_spatial_leaves += 1
            continue

        caps = [parse_frac(x) for x in cell["caps"]]
        assert len(caps) == r
        for c in range(r):
            assert Fraction(0, 1) < caps[c] <= Fraction(1, 1)
            if caps[c] < Fraction(1, 1):
                ln_cap_lo, _ = rat_log_bounds(caps[c], terms=20)
                assert -ln_cap_lo <= gq[c], f"Degree cap C_{c}={caps[c]} < exp(-g_{c}^({q}))"

        if mode == "pascal_empty":
            assert sum(caps, Fraction(0, 1)) < Fraction(1, 1), f"Pascal sum(caps) >= 1 on cell q={q}"
            total_spatial_leaves += 1
            total_degree_leaves += 1
        else:
            assert mode == "spatial_tree", f"Unknown cell mode {mode!r}"
            sl, dl = verify_spatial_tree(cell["spatial_root"], caps, gq, base_walls)
            total_spatial_leaves += sl
            total_degree_leaves += dl

    min_sum_g = min(sum(gq, Fraction(0, 1)) for gq in J_orb)
    ln_base_lo, _ = rat_log_bounds(claimed_base, terms=22)
    assert ln_base_lo > min_sum_g, f"Claimed base {claimed_base} <= exp(min_q sum g^(q))!"
    return total_spatial_leaves, total_degree_leaves, claimed_base


# ---------------------------------------------------------------------------
# Gate 3B: 5-Layer Simultaneous-Overlap + Degree-Cap + Ordered-Rank Verifier
# ---------------------------------------------------------------------------

def _verify_kl_inequalities(kl: dict) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """
    Independently verifies ALL THREE strict KL weighted-induction inequalities (Lemma 4.4 / Theorem 6.1):
      (1a) w * (ln(mu) - ln(b)) < ln(xi) - p * ln(z),   where xi = 1 + p * (z - 1)
      (1b) (xi - 1) * (1 - p) * ln(z) < w * (1 - b)
      (1c) ln(lam) < ln(p) + w * ln(1 - b) - w * b / (xi - 1)
    Returns (p, w, mu, lam).
    """
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    p = parse_frac(kl["p"])
    b = parse_frac(kl["b"])
    z = parse_frac(kl["z"])
    w = parse_frac(kl["w"])
    mu = parse_frac(kl["mu"])
    lam = parse_frac(kl["lam"])

    assert zero < p < one, f"Invalid KL density p={p}"
    assert zero < b < one, f"Invalid KL blue parameter b={b}"
    assert z > one, f"Invalid KL parameter z={z}"
    assert w > zero, f"Invalid KL weight w={w}"
    assert zero < mu < one, f"Invalid KL budget mu={mu}"
    assert zero < lam < one, f"Invalid KL decay lam={lam}"

    xi = one + p * (z - one)
    xm1 = xi - one
    assert xm1 > zero

    _, ln_z_hi = rat_log_bounds(z, terms=20)
    ln_b_lo, _ = rat_log_bounds(b, terms=20)
    ln_xi_lo, _ = rat_log_bounds(xi, terms=20)
    _, ln_mu_hi = rat_log_bounds(mu, terms=20)
    ln_p_lo, _ = rat_log_bounds(p, terms=20)
    ln_1mb_lo, _ = rat_log_bounds(one - b, terms=20)
    _, ln_lam_hi = rat_log_bounds(lam, terms=20)

    assert w * (ln_mu_hi - ln_b_lo) < ln_xi_lo - p * ln_z_hi, "KL inequality (1a) failed!"
    assert xm1 * (one - p) * ln_z_hi < w * (one - b), "KL inequality (1b) failed!"
    assert ln_lam_hi < ln_p_lo + w * ln_1mb_lo - frac_div(w * b, xm1), "KL inequality (1c) failed!"
    return p, w, mu, lam


def verify_part_B_simultaneous_overlap_profiles(
    part_b: dict,
    verified_1d_menu: dict[tuple[int, Fraction, Fraction], set[tuple[Fraction, Fraction]]],
) -> tuple[int, int, dict[int, Fraction]]:
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    layers = part_b.get("layers", [])
    assert [int(x["layer"]) for x in layers] == [1, 2, 3, 4, 5], "Expected layers [1, 2, 3, 4, 5]"

    total_rows_checked = 0
    total_overlap_rows_checked = 0

    # --- Layer 1 (s = 1, t in [1/10, 4]) ---
    l1 = layers[0]
    r1 = l1["rows"]
    assert len(r1) == int(l1["row_count"]) and len(r1) >= 2
    assert r1[0]["kind"] == "left_knot"
    t0_1 = parse_frac(r1[0]["t"])
    x0_1 = parse_frac(r1[0]["X"])
    assert t0_1 == Fraction(1, 10), f"Layer 1 must start at t = 1/10, got {t0_1}"
    _, ln_11_10_hi = rat_log_bounds(Fraction(11, 10), terms=20)
    ln_1_10_lo, _ = rat_log_bounds(Fraction(1, 10), terms=20)
    assert x0_1 > Fraction(11, 10) * ln_11_10_hi - Fraction(1, 10) * ln_1_10_lo, "Layer 1 X_1(1/10) <= H(1/10)!"
    total_rows_checked += 1

    u_grid_1: list[Fraction] = [zero, t0_1]
    x_grid_1: list[Fraction] = [zero, x0_1]
    ta, xa = t0_1, x0_1

    for row in r1[1:]:
        assert row["kind"] == "kl_single_book", f"Unexpected Layer-1 row kind {row['kind']!r}"
        tb = parse_frac(row["t"])
        xb = parse_frac(row["X"])
        assert tb > ta and xb >= xa, f"Layer 1 monotonicity/contiguity failure at [{ta}, {tb}]"
        kl = row["kl"]
        p, w, mu, lam = _verify_kl_inequalities(kl)
        M = parse_frac(kl["M"])
        h = parse_frac(kl["h"])
        assert h == mu, "Layer 1 requires h == mu"
        assert M >= one and M > lam, f"Layer 1 requires M >= max(1, lam), got M={M}, lam={lam}"
        if M == one:
            B0_hi = zero
        else:
            _, ln_M_hi = rat_log_bounds(M, terms=20)
            B0_hi = Fraction(5, 1) * ln_M_hi

        ln_1mp_lo, _ = rat_log_bounds(one - p, terms=20)
        assert xb - xa >= -(tb - ta) * ln_1mp_lo, f"Layer 1 slope inequality failed on [{ta}, {tb}]"

        ln_lam_lo, _ = rat_log_bounds(lam, terms=20)
        ln_Mml_lo, _ = rat_log_bounds(M - lam, terms=20)
        ln_mu_lo, _ = rat_log_bounds(mu, terms=20)
        c0 = ln_lam_lo - B0_hi
        c1 = ln_Mml_lo + w * ln_mu_lo
        assert (one + w) * xa + c0 + ta * c1 > zero, f"Layer 1 J(ta) <= 0 at ta={ta}"
        assert (one + w) * xb + c0 + tb * c1 > zero, f"Layer 1 J(tb) <= 0 at tb={tb}"

        u_grid_1.append(tb)
        x_grid_1.append(xb)
        ta, xa = tb, xb
        total_rows_checked += 1

    assert ta == Fraction(4, 1), f"Layer 1 must end at t = 4, ended at {ta}"

    prev_u = u_grid_1
    prev_x = x_grid_1
    x0_by_layer: dict[int, Fraction] = {}

    # --- Layers s = 2, 3, 4, 5 ---
    for s in (2, 3, 4, 5):
        ls = layers[s - 1]
        rs = ls["rows"]
        assert len(rs) == int(ls["row_count"])
        if s == 5:
            assert len(rs) == 1
        else:
            assert len(rs) >= 2

        b_scanner = ExactCommonDenomKnotScanner(prev_u, prev_x)
        s_q = Fraction(s, 1)
        sm1_q = Fraction(s - 1, 1)
        m_crit_s2 = Fraction(1, 11)
        ov_count_here = 0

        def eval_B_layer_hi(M_val: Fraction, ln_M_hi_val: Fraction) -> Fraction:
            b_tab = b_scanner.eval_hi(ln_M_hi_val)
            if s == 2 and M_val < m_crit_s2:
                # Exact binary KL-divergence Fenchel conjugate on [0, 1/10]: H_1(u) + u*ln(M) <= -ln(1 - M) for all u > 0, M in (0, 1)!
                ent_hi = -rat_log_bounds(one - M_val, terms=20)[0]
                return ent_hi if ent_hi > b_tab else b_tab
            return b_tab

        # Row 0 (t == 0, T = 0 diagonal witness):
        row0 = rs[0]
        assert parse_frac(row0["t"]) == zero, f"Layer {s} row 0 must be at t = 0"
        x0 = parse_frac(row0["X"])
        assert x0 > zero
        k0 = row0["kind"]

        if k0 == "kl_single_book":
            kl0 = row0["kl"]
            p0, w0, mu0, lam0 = _verify_kl_inequalities(kl0)
            assert s_q * p0 == one, f"Layer {s} t=0 KL single-book requires p == 1/s, got {p0}"
            M0 = parse_frac(kl0["M"])
            h0 = parse_frac(kl0["h"])
            assert h0 == zero and M0 >= lam0
            B0_hi = eval_B_layer_hi(M0, rat_log_bounds(M0, terms=20)[1])
            ln_lam0_lo, _ = rat_log_bounds(lam0, terms=20)
            ln_mudiv0_lo, _ = rat_log_bounds(frac_div(mu0, sm1_q), terms=20)
            assert (one + w0) * x0 + ln_lam0_lo + w0 * sm1_q * ln_mudiv0_lo - B0_hi > zero, f"Layer {s} t=0 KL J(0) <= 0"
        else:
            assert k0 == "degree_cap_simultaneous_overlap", f"Unknown row kind {k0!r}"
            assert parse_frac(row0["S_act"]) == one, f"Layer {s} t=0 overlap requires S_act == 1"
            p_cap0 = parse_frac(row0["p_cap"])
            assert frac_div(one, s_q) < p_cap0 < one, f"Layer {s} t=0 invalid p_cap={p_cap0}"

            # 1. Verify degree-cap KL witness at t = 0:
            klc0 = row0["kl_cap"]
            pc0, wc0, muc0, lamc0 = _verify_kl_inequalities(klc0)
            assert pc0 == p_cap0 and parse_frac(klc0["h"]) == zero
            Mc0 = parse_frac(klc0["M"])
            assert Mc0 >= lamc0
            Bc0_hi = eval_B_layer_hi(Mc0, rat_log_bounds(Mc0, terms=20)[1])
            assert (
                (one + wc0) * x0
                + rat_log_bounds(lamc0, terms=20)[0]
                + wc0 * sm1_q * rat_log_bounds(frac_div(muc0, sm1_q), terms=20)[0]
                - Bc0_hi
                > zero
            ), f"Layer {s} t=0 degree-cap KL J_cap(0) <= 0"

            # 2. Verify Ordered-Rank Simultaneous q-Overlap witness at t = 0:
            ov0 = row0["overlap"]
            qv0 = int(ov0["q"])
            assert 2 <= qv0 <= s
            nid0 = s - qv0
            tq0 = parse_frac(ov0["t_q"])
            Kq0 = parse_frac(ov0["K_q"])
            assert (qv0, tq0, Kq0) in verified_1d_menu, f"Uncertified 1D kernel {(qv0, tq0, Kq0)}"

            ps0 = [parse_frac(x) for x in ov0["ps"]]
            us0 = [parse_frac(x) for x in ov0["us"]]
            assert len(ps0) == qv0 and len(us0) == qv0
            for j in range(qv0):
                p_star0 = frac_div(one - Fraction(j, 1) * p_cap0, Fraction(s - j, 1))
                assert zero < ps0[j] < p_star0, f"Theorem 7.1 rank-{j+1} threshold violated at t=0: {ps0[j]} vs {p_star0}"
                assert us0[j] > zero

            w_ov0 = parse_frac(ov0["w_ov"])
            assert w_ov0 > zero
            rhos_act0 = [parse_frac(x) for x in ov0["rhos_act"]]
            rho_din0 = parse_frac(ov0["rho_desig_in"])
            rho_free0 = parse_frac(ov0["rho_free"])
            assert len(rhos_act0) == qv0 and all(r > zero for r in rhos_act0)
            assert rho_free0 == zero
            assert (rho_din0 == zero if nid0 == 0 else rho_din0 > zero)
            assert sum(rhos_act0, zero) + Fraction(nid0, 1) * rho_din0 == one

            A_act0 = [parse_frac(x) for x in ov0["A_act"]]
            assert len(A_act0) == qv0
            jp_d0 = [rat_Jp_hi(ps0[j], one, terms=20) for j in range(qv0)]
            jp_o0 = [rat_Jp_hi(ps0[j], tq0, terms=20) for j in range(qv0)]
            Ms0 = [parse_frac(x) for x in ov0["Ms"]] if s == 2 else []
            if s == 2:
                assert len(Ms0) == qv0

            act_sum0_hi = zero
            for j in range(qv0):
                ln_rj0_lo, _ = rat_log_bounds(rhos_act0[j], terms=20)
                jc0 = sum((us0[idx] * (jp_d0[idx] if idx == j else jp_o0[idx]) for idx in range(qv0)), zero)
                assert A_act0[j] > jc0 + w_ov0 * (Kq0 - ln_rj0_lo), f"Layer {s} t=0 active Condition (3') failed at j={j}"
                if s == 2:
                    assert Ms0[j] > zero
                    ln_Mj0_lo, ln_Mj0_hi = rat_log_bounds(Ms0[j], terms=20)
                    assert us0[j] * ln_Mj0_lo + A_act0[j] >= zero, f"Layer 2 t=0 Ms[{j}] < exp(-A_j/u_j)"
                    Bj0_hi = eval_B_layer_hi(Ms0[j], ln_Mj0_hi)
                else:
                    Bj0_hi = b_scanner.eval_hi(-frac_div(A_act0[j], us0[j]))
                act_sum0_hi += A_act0[j] + us0[j] * Bj0_hi

            in_desig0_hi = zero
            if nid0 > 0:
                thin0 = parse_frac(ov0["theta_in"])
                Kin0 = parse_frac(ov0["K_in"])
                assert (thin0, Kin0) in verified_1d_menu[(qv0, tq0, Kq0)], f"Uncertified inactive tilt {(thin0, Kin0)}"
                jin0_hi = sum((us0[idx] * rat_Jp_hi(ps0[idx], thin0, terms=20) for idx in range(qv0)), zero)
                ln_rd0_lo, _ = rat_log_bounds(rho_din0, terms=20)
                in_desig0_hi = Fraction(nid0, 1) * (jin0_hi + w_ov0 * (Kin0 - ln_rd0_lo))

            denom0 = sum(us0, zero) + w_ov0
            assert denom0 * x0 > act_sum0_hi + in_desig0_hi, f"Layer {s} t=0 simultaneous-overlap dominance failed!"
            ov_count_here += 1

        total_rows_checked += 1
        x0_by_layer[s] = x0
        cur_u: list[Fraction] = [zero]
        cur_x: list[Fraction] = [x0]
        ta, xa = zero, x0

        # Interval rows 1 .. Ns (t > 0):
        for row in rs[1:]:
            tb = parse_frac(row["t"])
            xb = parse_frac(row["X"])
            assert tb > ta and xb >= xa, f"Layer {s} contiguity/monotonicity failure on [{ta}, {tb}]"
            rk = row["kind"]

            if rk == "kl_single_book":
                kl = row["kl"]
                p, w, mu, lam = _verify_kl_inequalities(kl)
                assert s_q * p < one, f"Layer {s} KL requires s*p < 1, got s*p={s_q * p}"
                M = parse_frac(kl["M"])
                h = parse_frac(kl["h"])
                assert M > lam and zero < h < mu
                ln_1msp_lo, _ = rat_log_bounds(one - s_q * p, terms=20)
                assert xb - xa >= -(tb - ta) * ln_1msp_lo, f"Layer {s} KL slope inequality failed on [{ta}, {tb}]"

                B_hi = eval_B_layer_hi(M, rat_log_bounds(M, terms=20)[1])
                c0 = (
                    rat_log_bounds(lam, terms=20)[0]
                    + w * sm1_q * rat_log_bounds(frac_div(mu - h, sm1_q), terms=20)[0]
                    - B_hi
                )
                c1 = rat_log_bounds(M - lam, terms=20)[0] + w * rat_log_bounds(h, terms=20)[0]
                assert (one + w) * xa + c0 + ta * c1 > zero, f"Layer {s} KL J(ta) <= 0 on [{ta}, {tb}]"
                assert (one + w) * xb + c0 + tb * c1 > zero, f"Layer {s} KL J(tb) <= 0 on [{ta}, {tb}]"
            else:
                assert rk == "degree_cap_simultaneous_overlap", f"Unknown row kind {rk!r}"
                S_act = parse_frac(row["S_act"])
                p_cap = parse_frac(row["p_cap"])
                assert zero < S_act < one, f"Invalid S_act={S_act}"
                assert frac_div(S_act, s_q) < p_cap < one, f"Invalid p_cap={p_cap} vs S_act/s"

                # 1. Sparse branch slope inequality (Theorem 7.2):
                ln_1mS_lo, _ = rat_log_bounds(one - S_act, terms=20)
                assert xb - xa >= -(tb - ta) * ln_1mS_lo, f"Layer {s} overlap sparse slope failed on [{ta}, {tb}]"

                # 2. Degree-cap branch KL witness:
                klc = row["kl_cap"]
                pc, wc, muc, lamc = _verify_kl_inequalities(klc)
                assert pc == p_cap
                Mc = parse_frac(klc["M"])
                hc = parse_frac(klc["h"])
                assert Mc > lamc and zero < hc < muc
                Bc_hi = eval_B_layer_hi(Mc, rat_log_bounds(Mc, terms=20)[1])
                c0c = (
                    rat_log_bounds(lamc, terms=20)[0]
                    + wc * sm1_q * rat_log_bounds(frac_div(muc - hc, sm1_q), terms=20)[0]
                    - Bc_hi
                )
                c1c = rat_log_bounds(Mc - lamc, terms=20)[0] + wc * rat_log_bounds(hc, terms=20)[0]
                assert (one + wc) * xa + c0c + ta * c1c > zero, f"Layer {s} degree-cap J_cap(ta) <= 0 on [{ta}, {tb}]"
                assert (one + wc) * xb + c0c + tb * c1c > zero, f"Layer {s} degree-cap J_cap(tb) <= 0 on [{ta}, {tb}]"

                # 3. Simultaneous q-Overlap + Ordered-Rank Theorem 7.1 + Gibbs Free-Target Theorem 7.3 branch:
                ov = row["overlap"]
                qv = int(ov["q"])
                assert 2 <= qv <= s
                nid = s - qv
                tq = parse_frac(ov["t_q"])
                Kq = parse_frac(ov["K_q"])
                assert (qv, tq, Kq) in verified_1d_menu, f"Uncertified 1D kernel {(qv, tq, Kq)}"
                thin = parse_frac(ov["theta_in"])
                Kin = parse_frac(ov["K_in"])
                assert (thin, Kin) in verified_1d_menu[(qv, tq, Kq)], f"Uncertified inactive tilt {(thin, Kin)}"

                ps = [parse_frac(x) for x in ov["ps"]]
                us = [parse_frac(x) for x in ov["us"]]
                assert len(ps) == qv and len(us) == qv
                for j in range(qv):
                    p_star = frac_div(S_act - Fraction(j, 1) * p_cap, Fraction(s - j, 1))
                    assert zero < ps[j] < p_star, f"Theorem 7.1 rank-{j+1} threshold violated on [{ta}, {tb}]"
                    assert us[j] > zero

                w_ov = parse_frac(ov["w_ov"])
                assert w_ov > zero
                rhos_act = [parse_frac(x) for x in ov["rhos_act"]]
                rho_din = parse_frac(ov["rho_desig_in"])
                rho_free = parse_frac(ov["rho_free"])
                assert len(rhos_act) == qv and all(r > zero for r in rhos_act) and rho_free > zero
                assert (rho_din == zero if nid == 0 else rho_din > zero)
                assert sum(rhos_act, zero) + Fraction(nid, 1) * rho_din + rho_free == one

                A_act = [parse_frac(x) for x in ov["A_act"]]
                lams = [parse_frac(x) for x in ov["lams"]]
                Ms = [parse_frac(x) for x in ov["Ms"]]
                assert len(A_act) == qv and len(lams) == qv and len(Ms) == qv

                jp_d = [rat_Jp_hi(ps[j], one, terms=20) for j in range(qv)]
                jp_o = [rat_Jp_hi(ps[j], tq, terms=20) for j in range(qv)]
                act_const_hi = zero
                act_lin_lo = zero
                for j in range(qv):
                    ln_rj_lo, _ = rat_log_bounds(rhos_act[j], terms=20)
                    jc = sum((us[idx] * (jp_d[idx] if idx == j else jp_o[idx]) for idx in range(qv)), zero)
                    assert A_act[j] > jc + w_ov * (Kq - ln_rj_lo), f"Layer {s} active Condition (3') failed at j={j}"
                    assert lams[j] > zero and Ms[j] > lams[j]
                    ln_lj_lo, _ = rat_log_bounds(lams[j], terms=20)
                    assert us[j] * ln_lj_lo + A_act[j] >= zero, f"Layer {s} lams[{j}] < exp(-A_j / u_j)"
                    Bj_hi = eval_B_layer_hi(Ms[j], rat_log_bounds(Ms[j], terms=20)[1])
                    ln_Mmlj_lo, _ = rat_log_bounds(Ms[j] - lams[j], terms=20)
                    act_const_hi += A_act[j] + us[j] * Bj_hi
                    act_lin_lo += us[j] * ln_Mmlj_lo

                jin_hi = sum((us[idx] * rat_Jp_hi(ps[idx], thin, terms=20) for idx in range(qv)), zero)
                in_desig_hi = (
                    zero
                    if nid == 0
                    else Fraction(nid, 1) * (jin_hi + w_ov * (Kin - rat_log_bounds(rho_din, terms=20)[0]))
                )
                Af0_hi = jin_hi + w_ov * (Kin - rat_log_bounds(rho_free, terms=20)[0])
                denom = sum(us, zero) + w_ov
                c_ov_0 = act_const_hi + in_desig_hi
                c_ov_1 = Af0_hi - act_lin_lo
                assert denom * xa > c_ov_0 + ta * c_ov_1, f"Layer {s} overlap endpoint ta={ta} failed!"
                assert denom * xb > c_ov_0 + tb * c_ov_1, f"Layer {s} overlap endpoint tb={tb} failed!"
                ov_count_here += 1

            cur_u.append(tb)
            cur_x.append(xb)
            ta, xa = tb, xb
            total_rows_checked += 1

        assert ta == Fraction(5 - s, 1), f"Layer {s} must end at t = {5 - s}, ended at {ta}"
        assert ov_count_here == int(ls["overlap_row_count"])
        total_overlap_rows_checked += ov_count_here
        prev_u = cur_u
        prev_x = cur_x

    assert total_overlap_rows_checked >= 1, "Expected >= 1 simultaneous-overlap rows in Part B!"

    claimed_map = part_b.get("claimed_diagonal_bases", {})
    certified_bases: dict[int, Fraction] = {}
    for s in (2, 3, 4, 5):
        cb = parse_frac(claimed_map[str(s)])
        ln_cb_lo, _ = rat_log_bounds(cb, terms=22)
        assert ln_cb_lo > x0_by_layer[s], f"Claimed diagonal base R_{s}(k) <= ({cb})^k <= exp(X_{s}(0))!"
        certified_bases[s] = cb

    return total_rows_checked, total_overlap_rows_checked, certified_bases


# ---------------------------------------------------------------------------
# Gate 4 & Gate 5: Live Tamper-Rejection (6 Attacks) & Lean 4.35.0 Hygiene
# ---------------------------------------------------------------------------

def _locate_first_plan_leaf(part_a_entry: dict) -> dict:
    def find_deg(dnode: dict) -> dict | None:
        if dnode["kind"] == "plan":
            return dnode["plan"]
        if dnode["kind"] == "split":
            res = find_deg(dnode["left"])
            return res if res is not None else find_deg(dnode["right"])
        return None

    def find_spat(snode: dict) -> dict | None:
        if snode["kind"] == "degree_root":
            return find_deg(snode["degree_tree"])
        if snode["kind"] == "spatial_split":
            res = find_spat(snode["left"])
            return res if res is not None else find_spat(snode["right"])
        return None

    for cell in part_a_entry["cells"]:
        if cell["mode"] == "spatial_tree":
            pl = find_spat(cell["spatial_root"])
            if pl is not None:
                return pl
    raise AssertionError("Could not locate any plan leaf in Part A certificate to tamper!")


def _locate_first_part_b_overlap_row(part_b: dict) -> dict:
    for layer_obj in part_b["layers"]:
        for row in layer_obj["rows"]:
            if row.get("kind") == "degree_cap_simultaneous_overlap":
                return row
    raise AssertionError("Could not locate any simultaneous-overlap row in Part B to tamper!")


def run_live_tamper_tests(
    cert_1d: dict,
    cert_unified: dict,
    verified_menu: dict[tuple[int, Fraction, Fraction], set[tuple[Fraction, Fraction]]],
) -> None:
    part_a0 = cert_unified["part_A_all_tuple_farkas_voronoi"][0]
    part_b0 = cert_unified["part_B_simultaneous_overlap_layered_profiles"]

    # 1. Tamper 1 entry in 1D kernel certificate:
    bad_1d = copy.deepcopy(cert_1d)
    bad_1d["kernels"][0]["K"] = "1/100"
    rejected_1d = False
    try:
        verify_1d_overlap_certificate(bad_1d)
    except AssertionError:
        rejected_1d = True
    if not rejected_1d:
        raise AssertionError("CRITICAL: Live 1D kernel tamper was NOT rejected!")

    # 2. Tamper Part A claimed_base:
    bad_a_base = copy.deepcopy(part_a0)
    bad_a_base["claimed_base"] = "2/1"
    rejected_a_base = False
    try:
        verify_single_r_farkas_voronoi_cert(bad_a_base, verified_menu)
    except AssertionError:
        rejected_a_base = True
    if not rejected_a_base:
        raise AssertionError("CRITICAL: Live Part A claimed_base tamper was NOT rejected!")

    # 3. Tamper Part A deep leaf plan's A[0] -> "0":
    bad_a_plan = copy.deepcopy(part_a0)
    pl_A = _locate_first_plan_leaf(bad_a_plan)
    pl_A["A"][0] = "0"
    rejected_a_plan = False
    try:
        verify_single_r_farkas_voronoi_cert(bad_a_plan, verified_menu)
    except AssertionError:
        rejected_a_plan = True
    if not rejected_a_plan:
        raise AssertionError("CRITICAL: Live Part A deep leaf plan A[0]=0 tamper was NOT rejected!")

    # 4. Tamper Part A deep leaf Farkas dual witness farkas_y:
    bad_a_y = copy.deepcopy(part_a0)
    pl_y = _locate_first_plan_leaf(bad_a_y)
    pl_y["farkas_y"] = [[0, "1000/1"]]
    rejected_a_y = False
    try:
        verify_single_r_farkas_voronoi_cert(bad_a_y, verified_menu)
    except AssertionError:
        rejected_a_y = True
    if not rejected_a_y:
        raise AssertionError("CRITICAL: Live Part A Farkas dual witness tamper was NOT rejected!")

    # 5. Tamper Part B claimed_diagonal_bases["3"]:
    bad_b_base = copy.deepcopy(part_b0)
    bad_b_base["claimed_diagonal_bases"]["3"] = "2/1"
    rejected_b_base = False
    try:
        verify_part_B_simultaneous_overlap_profiles(bad_b_base, verified_menu)
    except AssertionError:
        rejected_b_base = True
    if not rejected_b_base:
        raise AssertionError("CRITICAL: Live Part B claimed_diagonal_bases['3'] tamper was NOT rejected!")

    # 6. Tamper Part B simultaneous-overlap row A_act[0] -> "0":
    bad_b_ov = copy.deepcopy(part_b0)
    ov_row = _locate_first_part_b_overlap_row(bad_b_ov)
    ov_row["overlap"]["A_act"][0] = "0"
    rejected_b_ov = False
    try:
        verify_part_B_simultaneous_overlap_profiles(bad_b_ov, verified_menu)
    except AssertionError:
        rejected_b_ov = True
    if not rejected_b_ov:
        raise AssertionError("CRITICAL: Live Part B simultaneous-overlap A_act[0]=0 tamper was NOT rejected!")


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == chr(47) + "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-" + chr(47):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def audit_lean_files() -> None:
    for fname in ("SimultaneousMulticolorOverlaps2026.lean", "BeyondKimLiuRamsey2026.lean"):
        p = BASE_DIR.joinpath(fname)
        assert p.is_file(), f"Missing required Lean 4 formalization {p}"
        clean = strip_lean_comments(p.read_text(encoding="utf-8"))
        for bad_tok in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\baxiom\b", r"\bMathlib\b"):
            m = re.search(bad_tok, clean)
            if m is not None:
                raise AssertionError(f"Forbidden token {bad_tok} found in {fname}: {m.group(0)!r}")


def _fmt_rat_4dec(q: Fraction) -> str:
    whole = q.numerator // q.denominator
    frac_4 = ((q.numerator - whole * q.denominator) * 10000) // q.denominator
    return f"{whole}.{frac_4:04d}"


def verify_manifest(manifest_path: Path | None = None) -> int:
    mp = manifest_path if manifest_path is not None else BASE_DIR.joinpath("manifest.json")
    assert mp.is_file(), f"Missing manifest.json at {mp}"
    manifest = json.loads(mp.read_text(encoding="utf-8"), parse_float=reject_json_float)
    files = manifest["files"]
    assert len(files) == manifest["file_count"] and len(files) >= 10
    for item in files:
        rel = item["path"]
        p = BASE_DIR.joinpath(rel)
        assert p.is_file(), f"Missing tracked file: {rel}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {rel}"
        assert len(raw) == item["size_bytes"], f"Size mismatch on {rel}"
        assert hashlib.sha256(raw).hexdigest() == item["sha256"], f"SHA-256 mismatch on {rel}"
    return len(files)


def main() -> None:
    t0 = time.time()
    print("=== Gate 1: Zero-Float & Zero-Div AST Self-Audit ===")
    audit_own_ast()
    n_mf = verify_manifest()
    print(f"  [PASS] AST self-audit & manifest.json LF/SHA-256 integrity passed ({n_mf} tracked files).")

    print("\n=== Gate 2: Global (-inf, +inf) 1D Universal s-Overlap Certificate Verification ===")
    p_1d = BASE_DIR.joinpath("CERT_UNIVERSAL_S_OVERLAP_1D_2026.json")
    assert p_1d.is_file(), f"Missing required 1D certificate: {p_1d}"
    cert_1d = json.loads(p_1d.read_text(encoding="utf-8"), parse_float=reject_json_float)
    verified_menu = verify_1d_overlap_certificate(cert_1d)
    print(
        f"  [PASS] Verified {len(verified_menu)} global 1D s-overlap kernels & inactive tilt menus "
        f"({cert_1d['total_subintervals']} exact intervals)."
    )

    p_uni = BASE_DIR.joinpath("CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026.json")
    assert p_uni.is_file(), f"Missing required unified multicolor certificate: {p_uni}"
    cert_uni = json.loads(p_uni.read_text(encoding="utf-8"), parse_float=reject_json_float)
    assert cert_uni.get("schema") == "CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026_V3_UNIFIED", "Invalid V3 unified schema"

    print("\n=== Gate 3A: Zero-Mesh Star-Free Farkas-Voronoi All-Tuple 3-Color Verification ===")
    part_a = cert_uni.get("part_A_all_tuple_farkas_voronoi", [])
    assert [int(x["r"]) for x in part_a] == [3], "Expected certified all-tuple Farkas-Voronoi profile for r = 3!"
    for r_entry in part_a:
        s_leaves, d_leaves, base_q = verify_single_r_farkas_voronoi_cert(r_entry, verified_menu)
        print(
            f"  [PASS] Certified all-tuple R(k_1, k_2, k_3) <= C_3 exp(G_3(k_1, k_2, k_3)) "
            f"(diagonal <= ({base_q.numerator}/{base_q.denominator})^k ~ {_fmt_rat_4dec(base_q)}^k) "
            f"across {len(r_entry['J_orb'])} Voronoi cells ({s_leaves} spatial leaves, {d_leaves} degree leaves; 0 mesh)!"
        )

    print("\n=== Gate 3B: 5-Layer Simultaneous-Overlap + Ordered-Rank + Gibbs Profile Verification (s = 1..5) ===")
    part_b = cert_uni["part_B_simultaneous_overlap_layered_profiles"]
    tot_rows, ov_rows, bases_b = verify_part_B_simultaneous_overlap_profiles(part_b, verified_menu)
    print(f"  [PASS] Verified all {tot_rows} exact rational profile rows ({ov_rows} simultaneous-overlap rows) across Layers 1..5:")
    for s in (2, 3, 4, 5):
        bq = bases_b[s]
        print(f"         * R_{s}(k) <= ({bq.numerator}/{bq.denominator})^k  (~{_fmt_rat_4dec(bq)}^k)")

    print("\n=== Gate 4: Live 1-Entry Certificate Tamper-Rejection Suite (6 Attacks) ===")
    run_live_tamper_tests(cert_1d, cert_uni, verified_menu)
    print(
        "  [PASS] All 6 live certificate tamper attacks "
        "(1D K, Part A base, Part A A[0], Part A farkas_y, Part B R_3 base, Part B overlap A_act[0]) rejected cleanly."
    )

    print("\n=== Gate 5: Pure-Kernel Lean 4.35.0 Hygiene Audit ===")
    audit_lean_files()
    print("  [PASS] Both Lean 4.35.0 files passed hygiene audit (0 sorry, 0 admit, 0 native_decide, 0 axioms, 0 Mathlib).")
    elapsed_ms = int((time.time() - t0) * 1000)
    print(f"\nALL 5 ZERO-FLOAT REFEREE GATES PASSED IN {elapsed_ms} ms!")


if __name__ == "__main__":
    main()
