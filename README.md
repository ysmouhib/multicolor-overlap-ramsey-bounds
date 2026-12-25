# Multicolor Simultaneous Subset-Overlap Ramsey Bounds

[![CI](https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean-toolchain)
[![Verifier](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20zero--float-brightgreen.svg)](verify_all.py)
[![Manifest](https://img.shields.io/badge/manifest-11%20SHA--256%20files-007ec6.svg)](manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25538926-007ec6.svg)](https://doi.org/10.5281/zenodo.25538926)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)  
**Companion End-to-End `SimpleGraph` Lean 4 Formalization:** [`ysmouhib/kim-liu-ramsey-lean4`](https://github.com/ysmouhib/kim-liu-ramsey-lean4) ([`10.5281/zenodo.25538915`](https://doi.org/10.5281/zenodo.25538915); `3.628^k`, `3.546^k`, `3.499^k`, `24.24^k`, `24.13^k`, `249.23^k`, `248.50^k`)

Self-contained, zero-float research package developing **Multicolor Simultaneous Subset-Overlap Theory**, **Bipartite Degree-Cap & Ordered-Rank Pigeonhole Filtering**, **Gibbs Free-Target Entropy Cancellation**, and **Zero-Mesh Star-Free Farkas–Voronoi Concave Envelopes** to certify exponential improvements across multicolor diagonal and all-tuple off-diagonal Ramsey numbers beyond Jaehoon Kim & Hong Liu's weighted-book framework (*"Reading books with weights improves Ramsey upper bounds"*, [`arXiv:2612.22375`](https://arxiv.org/abs/2612.22375)).

![Multicolor Simultaneous Subset-Overlap Architecture](illustrations/00_overview.svg)

---

## Summary of Certified Mathematical Bounds

| Target Ramsey Quantity | Kim & Liu (`arXiv:2612.22375`) | **This Repository** | Exact Rational Base | Provenance & Trust Boundary | New Mechanism |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **$R_3(k)$ (Zero-Descent Overlap)** | $24.24^k$ | **$23.0204^k$** | `57551/2500` | **Tier 1** (overlap/cap/Gibbs lemmas) + **Tier 3** (`Fraction` profile) | Zero descent, zero target windows — Simultaneous 2- & 3-Overlaps + Degree-Cap + Ordered-Rank + Gibbs Cancellation |
| **$R_4(k)$ (Zero-Descent Tower)** | $249.23^k$ | **$236.3960^k$** | `59099/250` | **Tier 1** (lemmas) + **Tier 3** (`Fraction` profile) | Zero descent — 5-Layer Simultaneous-Overlap Tower (`-12.83` vs Kim–Liu) |
| **$R_5(k)$ (Zero-Descent Tower)** | $> 3125^k$ ($5^5$) | **$3088.1200^k$** | `77203/25` | **Tier 1** (lemmas) + **Tier 3** (`Fraction` profile) | Zero descent — Breaks $5^5 = 3125^k$ single-book barrier by **`-36.88`** |
| **All-Tuple $R(k_1, k_2, k_3)$** | *1D slice only* | **$\le C_3 e^{G_3(\mathbf{k})}$** (*diag* $`23.6305^k`$) | `47261/2000` (*diag*) | **Tier 1** (Farkas soundness) + **Tier 3** (`54`-cell dual) | Zero mesh discretization — 54-cell Star-Free Farkas–Voronoi Concave Envelope for **all** $(k_1, k_2, k_3) \in \mathbb{N}^3$ |
| **$R_2(k)$ (Layer-2 Overlap)** | $3.546^k$ | **$3.3519^k$** | `33519/10000` | **Tier 1** (lemmas) + **Tier 3** (`Fraction` profile) | Zero descent — Layer-2 Simultaneous 2-Overlap + Binary-KL Fenchel Conjugate (feeds Layer 3) |
| **$R(k, k)$ (Single-Book Slabs)** | $3.546^k$ | **$3.47049^k$** (*2-pass:* $`3.526^k`$) | `347049/100000` | **Tier 1** (slab lemma + `0`-ax `3.526^k` cert) + **Tier 3** (DAG) | Zero descent — Log-Convex Multi-Book Density Slabs |
| **$R(k, k)$ (Core Descent DAG)** | $3.546^k$ | **$3.46312^k$** | `43289/12500` | **Tier 1** (core-potential lemmas) + **Tier 3** (`2,575`-node DAG) | Minimum-Degree Core Potential + 19-Stage Descent Proof DAG |
| **$`R_3(k)`$ (Kernel Rational Chain)** | $`24.24^k`$ | **$`23.9745^k < 24^k`$** (*+$`23.9574^k`$ DAG*) | `47949/2000` | **Tier 1** (`0`-Axiom Lean 4 Kernel Rational-Chain Cert `checkR3Below24Cert = true`) + **Tier 3** | Single-pivot Level-1 descent rational chain checked in Lean's kernel (`0` axioms) |

> [!IMPORTANT]
> **Explicit Trust-Boundary & Notation Box:**
> - **Tier-1 Lean 4 Scope vs. Companion `SimpleGraph` Formalization:** The `32` exported theorems across `SimultaneousMulticolorOverlaps2026.lean` (`21`) and `BeyondKimLiuRamsey2026.lean` (`11`) do **not** define `SimpleGraph` or `EdgeColoring` inside Lean: `25` prove exact discrete algebraic, SOS, LP-duality, degree-cap, Gibbs-cancellation, slab-convexity, core-potential, and $C_5$ obstruction lemmas, while `7` are `by decide` rational arithmetic kernel certificates (including `beyond_kim_liu_r3_below_24_cert : checkR3Below24Cert = true` with `0` axioms). The headline exponential Ramsey bounds (`23.0204^k`, `236.3960^k`, `3088.1200^k`, `23.6305^k`, `3.47049^k`, `3.46312^k`) are certified by `6.64 MB` of AST-audited zero-float Python `Fraction` certificates interfacing with Kim–Liu & simultaneous-overlap extremal-weight Gram induction. For 100% end-to-end graph-level `SimpleGraph`/`EdgeColoring` Lean 4 proofs (`3.628^k`, `3.546^k`, `3.499^k`, `24.24^k`, `24.13^k`, `249.23^k`, `248.50^k`), see [`ysmouhib/kim-liu-ramsey-lean4`](https://github.com/ysmouhib/kim-liu-ramsey-lean4).
> - **Quantifier Conventions:** All diagonal bounds $`R_r(k) \le B^k`$ carry the eventual-$`k`$ quantifier ($`\exists K_0, \forall k \ge K_0, R_r(k) \le B^k`$). By contrast, Part A's 54-cell Farkas–Voronoi envelope holds uniformly for **all** tuples $`(k_1, k_2, k_3) \in \mathbb{N}^3`$: $`R(k_1, k_2, k_3) \le C_3 \exp(G_3(k_1, k_2, k_3))`$ for an explicit base-case constant $`C_3`$.
> - **Strict Verifier Guards:** `verify_multicolor_simultaneous_overlaps_2026.py` enforces strict overlap-step budget `s_f * sig < 1` and exact lower-bound right-tail domination `(Delta_q * S_max - B_c / (d^2 S_max)) * exp_smax_lo >= 1 + a1`, matched identically by `rtNet` in `SimultaneousMulticolorOverlaps2026.lean`.

---

## 60-Second Quickstart

```bash
git clone --depth 1 https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds.git
cd multicolor-overlap-ramsey-bounds

# 1. Fast AST, LF/SHA-256 manifest, Lean static lint, & live tamper-rejection tests (<1s)
python3 -m unittest discover -s tests -v

# 2. Pure-kernel Lean 4.35.0 build & dynamic Lean.collectAxioms audit (~20s, zero Mathlib)
python3 audit_lean_axioms.py

# 3. Full standalone zero-float replay across all 12 gates & 12 live tamper tests (~95s)
python3 verify_all.py
```

---

## 5-Tier Verification Architecture

| Tier | Standard | Scope in This Repository |
| :--- | :--- | :--- |
| **Tier 1** | **Pure Lean `4.35.0` Kernel (`Init`-only)** | `2` modules (`1,714` lines, `32` exported / `58` source theorems, **`191` `.thmInfo` decls**: `75` `[]`, `116` standard, `0 sorryAx`, `0 native_decide`, `0` custom axioms). |
| **Tier 2** | Lean `native_decide` | **Unused (`0` declarations).** |
| **Tier 3** | **Zero-Float Exact Python `Fraction` Verifiers** | `verify_multicolor_simultaneous_overlaps_2026.py` (`5` gates + `6` live tamper tests) and `verify_beyond_kim_liu_2026.py` (`7` gates + `6` live tamper tests) auditing `11` LF-clean SHA-256 files in [`manifest.json`](manifest.json) (`6,637,602` bytes; `0` floats, `0` `/`, `0` external deps): `21` global 1D $s$-overlap kernels (`27,133` exact intervals), `54` zero-mesh Farkas–Voronoi cells, `3,623` 5-layer profile rows (`382` overlap rows), and `2,575` proof-DAG nodes. |
| **Tier 4 / 5** | Solver-Assisted / Float-Only | **None (`0` solver-only claims, `0` floating-point artifacts).** |

See [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the complete architecture diagram and claim-to-artifact ledger, and [`manifest.json`](manifest.json) for canonical LF SHA-256 digests and exact byte sizes.

---

## Core Theoretical Novelties

1. **Universal $s$-Overlap Gram Tensor & Fenchel–Cauchy–Schwarz SOS Envelopes (`SimultaneousMulticolorOverlaps2026.lean`, §§1–5):** Extends two-neighborhood second-moment book overlaps to arbitrary active color subsets of size $s \ge 2$ inside an $r$-coloring. Proves exact division-free Lagrange variance-sum SOS domination (`universal_s_overlap_sos_envelope_exact`), Fenchel quadratic SOS domination (`fenchel_quadratic_sos_exact`), the **dimension-free crossover threshold** $t_* = \frac{1}{2} + \frac{1}{2}\sqrt{1 - \frac{1}{2\ln 2}} \approx 0.76374 > \frac{1}{2}$, barycentric inactive-color tilt domination, 3-overlap mixed-moment Gram factorization & regular-simplex obstruction certificates, and `21` globally certified rational 1D $s$-overlap kernels on $(-\infty, +\infty)$ for $s \in \{2, 3, 4, 5\}$.
2. **Bipartite Degree-Cap Filtering & Ordered-Rank Bounded-Sum Pigeonhole (`SimultaneousMulticolorOverlaps2026.lean`, §7):** For ordered active densities $d_{(1)} \ge \dots \ge d_{(s)}$ with $\sum_{i=1}^s d_i \le 1 - d_{\mathrm{free}}$, $(s - q + 1)\, d_{(q)} \le 1 - d_{\mathrm{free}}$ (`bounded_sum_pigeonhole_qth_largest`), while bipartite degree-cap filtering guarantees retention $1 - \sum_{c=1}^{s-q} d_c / \eta_c > 0$ with hard per-vertex degree caps $d_c(x) \le \eta_c |Y|$.
3. **Gibbs Free-Target Entropy Cancellation (`gibbs_free_target_exponent_bound`):** Decouples $G(j, \ell) M^{-(j+T)} \le G(\ell) \lambda^{-j} (M - \lambda)^{-T}$ across multicolor inductive layers (with binary-KL conjugate $-\ln(1 - M)$ on Layer 2), reducing coupled $(s - 1)$-color transitions to exact common-denominator Fenchel–Legendre scans.
4. **Zero-Mesh, Star-Free Farkas–Voronoi Concave Envelopes (§6 & Part A):** Combines Hardy–Littlewood–Pólya 2-swap rearrangement, concave-envelope discrete supergradients, and exact rational Farkas LP duality (`farkas_voronoi_strict_positivity`) across `54` Voronoi cells to certify $R(k_1, k_2, k_3) \le C_3 \exp(G_3(k_1, k_2, k_3))$ for all $(k_1, k_2, k_3) \in \mathbb{N}^3$ (diagonal `23.6305^k`) with zero mesh discretization.
5. **Log-Convex Multi-Book Slabs, Minimum-Degree Core Potential & $C_5$ Spectral Obstruction (`BeyondKimLiuRamsey2026.lean`):** Certifies multi-book density slabs (`3.47049^k`), minimum-degree core extraction (`3.46312^k`), single-pivot multicolor path cancellation, and the 5-vertex triangle-free $C_5$ two-pivot counterexample (`c5_two_pivot_spectral_obstruction`).

---

## Context in the Ramsey Literature & License

- **Multicolor Upper Bounds:** Improves Erdős–Szekeres (1935: $27^k / 256^k / 3125^k$), Balister et al. (*JAMS* 2026, `arXiv:2410.17197`: $(27 - 10^{-52})^k$), and Kim & Liu (`arXiv:2612.22375`: $24.24^k / 249.23^k / > 3125^k$) by **`-1.22` / `-12.83` / `-36.88`** with zero descent steps and zero target-page windows, alongside contemporary single-book multicolor explorations (e.g., Müller `24.10^k / 244.5^k / 3115^k` and Luxfeier's nested-window/descent single-book drafts).
- **2-Color Simultaneous-Overlap Context:** For $r = 2$, simultaneous two-neighborhood + PSD induction on Hexagon — led by Sukhatankar (extending down to `2.9921^k` in Swarm Math) and Grenfell (`2.9825^k`) — holds the 2-color record ahead of single-book weighted descent. This package bridges the simultaneous-overlap paradigm into **multicolor Ramsey theory ($r \ge 3$)** alongside the first uniform zero-mesh all-tuple 3-color concave envelope.
- **License & Citation:** Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.25538926`](https://doi.org/10.5281/zenodo.25538926) (`v1.0.0` DOI: [`10.5281/zenodo.25538927`](https://doi.org/10.5281/zenodo.25538927)). Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
