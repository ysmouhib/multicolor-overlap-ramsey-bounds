# Formal Blueprint & Trust-Boundary Map (`multicolor-overlap-ramsey-bounds`)

This blueprint documents the exact trust boundary between the **Tier-1 Lean `4.35.0` algebraic/combinatorial lemmas & `by decide` rational checkers**, the **Tier-3 AST-audited zero-float Python `Fraction` certificates**, and the **paper-level weighted-book / extremal-weight Gram induction reductions** interfacing with Kim & Liu (`arXiv:2612.22375`) and 2-color simultaneous-overlap induction.

> [!IMPORTANT]
> **Why `multicolor-overlap-ramsey-bounds` Is Separate from [`ysmouhib/kim-liu-ramsey-lean4`](https://github.com/ysmouhib/kim-liu-ramsey-lean4):**
> `kim-liu-ramsey-lean4` is a **100% end-to-end graph-level Lean 4 formalization** defining `SimpleGraph`, `EdgeColoring`, `HasClique`, Sinkhorn ascent, and polynomial surrogates directly inside Lean's kernel (proving `3.628^k`, `3.546^k`, `3.499^k`, `24.24^k`, `24.13^k`, `249.23^k`, `248.50^k` with zero external analytic bridge). By contrast, `multicolor-overlap-ramsey-bounds` does **not** define `SimpleGraph` or `EdgeColoring` inside Lean: its 32 Lean theorems formalize the discrete algebraic, SOS, Farkas-duality, degree-cap, Gibbs-cancellation, and obstruction lemmas plus 7 `by decide` rational arithmetic certificates, while its headline multicolor bounds (`23.0204^k`, `236.3960^k`, `3088.1200^k`, and the 54-cell all-tuple envelope) are certified by `6.64 MB` of Tier-3 zero-float Python `Fraction` certificates interfacing with the analytic extremal-weight induction framework.

## 1. Architecture & Verification Pipeline

```mermaid
flowchart TD
  SM["SimultaneousMulticolorOverlaps2026.lean (992 lines)<br/>21 exported thms (16 algebraic/SOS/LP/Gibbs + 5 by-decide certs)"]
  BK["BeyondKimLiuRamsey2026.lean (722 lines)<br/>11 exported thms (9 core/slab/C_5/cancel + 2 0-axiom by-decide certs)"]
  LA["audit_lean_axioms.py<br/>lake build + Lean.collectAxioms (191 .thmInfo: 75 [], 116 std, 0 bad)"]
  C1["CERT_UNIVERSAL_S_OVERLAP_1D_2026.json<br/>21 global 1D kernels, 27,133 intervals"]
  C2["CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026.json<br/>Part A: 54 Farkas-Voronoi cells · Part B: 3,623 5-layer rows"]
  C3["CERT_BEYOND_KIM_LIU_2026.json<br/>2,575-node rational DAG + single-pivot &amp; C_5 certs"]
  V1["verify_multicolor_simultaneous_overlaps_2026.py<br/>5 zero-float gates + 6 live tamper tests (strict s_f*sig &lt; 1 &amp; rtNet)"]
  V2["verify_beyond_kim_liu_2026.py<br/>7 zero-float gates + 6 live tamper tests"]
  MF["manifest.json (11 LF-clean SHA-256 files) + tests/test_verifier.py"]

  SM --> LA
  BK --> LA
  C1 --> V1
  C2 --> V1
  C3 --> V2
  V1 --> MF
  V2 --> MF
```

## 2. Claim-to-Artifact & Provenance Ledger

| Mathematical Claim | Exact Quantifier / Scope | Lean 4 Declaration(s) | Python Certificate / Verifier Gate | Provenance Tier |
| :--- | :--- | :--- | :--- | :--- |
| **Universal $s$-Overlap SOS, Crossover $t_*$, Barycenter & 3-Overlap Gram** | Exact division-free identities & simplex inequalities over `List Int` / `QNN` | `lagrange_sos_identity`, `universal_s_overlap_sos_envelope_exact`, `universal_s_overlap_envelope_le`, `fenchel_quadratic_sos_exact`, `asymptotic_crossover_threshold_iff`, `dimension_free_threshold_above_half`, `barycenter_inactive_domination_pow`, `gram_3overlap_mixed_moment_factorization`, `gram_3overlap_mixed_moment_nonneg` (`SimultaneousMulticolorOverlaps2026.lean`) | Audited by `audit_lean_axioms.py` | **Tier 1** (Pure Lean Kernel) |
| **Degree-Cap Filtering, Ordered-Rank Pigeonhole, Gibbs Cancellation & Farkas–Voronoi Soundness** | Exact discrete combinatorial & LP-duality lemmas | `rearrangement_2swap_le`, `concave_envelope_step_diff_ge`, `farkas_voronoi_strict_positivity`, `bounded_sum_pigeonhole_qth_largest`, `bipartite_degree_cap_filtering_soundness`, `gibbs_free_target_exponent_bound`, `ambient_page_clipping_le` (`SimultaneousMulticolorOverlaps2026.lean`) | Audited by `audit_lean_axioms.py` | **Tier 1** (Pure Lean Kernel) |
| **Core Potential, Slab Convexity & $C_5$ 2-Pivot Obstruction** | Exact finite-sum, power-product, and 5-vertex `Fin 5` graph counterexample lemmas | `min_degree_core_*` (`3`), `natMin_pow_le_prod_pow`, `strict_pow_mul_lt`, `slab_convex_domination_all_ij`, `row_homogeneous_blue_reweighting_invariant`, `c5_two_pivot_spectral_obstruction`, `multicolor_l1_descent_free_weight_cancellation` (`BeyondKimLiuRamsey2026.lean`) | Audited by `audit_lean_axioms.py` + `verify_beyond_kim_liu_2026.py` | **Tier 1** (Pure Lean Kernel) + **Tier 3** |
| **Kernel Rational-Chain Certificates (`3.526^k`, `23.9745^k`, `s=3,4,5` Global Kernels, Simplex Obstructions)** | `by decide` rational arithmetic inequalities interfacing with Kim–Liu / overlap induction | `beyond_kim_liu_two_pass_3_526_cert` (`[]`), `beyond_kim_liu_r3_below_24_cert` (`[]`), `universal_s{3,4,5}_global_kernel_cert` (with tightened `rtNet` tail guard), `regular_simplex_3overlap_obstruction_t{20,28}_cert` | Mirrored by `verify_beyond_kim_liu_2026.py` & `verify_multicolor_simultaneous_overlaps_2026.py` | **Tier 1** (rational arithmetic check) + **Tier 3** (analytic bridge) |
| **Zero-Descent Multicolor Bounds (`3.3519^k`, `23.0204^k`, `236.3960^k`, `3088.1200^k < 3125^k`)** | Eventual-$`k`$: $`\exists K_0, \forall k \ge K_0, R_r(k) \le B^k`$ | Algebraic step lemmas in `SimultaneousMulticolorOverlaps2026.lean` | `CERT_UNIVERSAL_S_OVERLAP_1D_2026.json` (`21` kernels, `27,133` intervals) + `CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026.json` Part B (`3,623` rows, `382` overlap rows); strict `s_f * sig < 1` & exact lower-bound Taylor envelope | **Tier 3** (Zero-float `Fraction` certificate + analytic overlap induction) |
| **All-Tuple 3-Color Concave Envelope ($R(k_1,k_2,k_3) \le C_3 e^{G_3(\mathbf{k})}$)** | Uniform over **all** $(k_1, k_2, k_3) \in \mathbb{N}^3$ (`0` mesh; diagonal `23.6305^k`) | `farkas_voronoi_strict_positivity`, `concave_envelope_step_diff_ge`, `rearrangement_2swap_le` | `CERT_MULTICOLOR_SIMULTANEOUS_OVERLAPS_2026.json` Part A (`54` Farkas–Voronoi cells) | **Tier 1** (Farkas soundness) + **Tier 3** (`54`-cell LP dual certificate) |
| **Single-Book Slabs (`3.47049^k`) & Core-Descent DAG (`3.46312^k`, `23.9574^k`)** | Eventual-$`k`$ single-book weighted induction | `slab_convex_domination_all_ij`, `min_degree_core_*`, `multicolor_l1_descent_free_weight_cancellation` | `CERT_BEYOND_KIM_LIU_2026.json` (`2,575`-node exact rational proof DAG) | **Tier 1** (core/slab lemmas) + **Tier 3** (proof DAG) |
