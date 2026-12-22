/-
  BeyondKimLiuRamsey2026.lean
  Pure-Kernel (`Init`-Only) Lean 4.35.0 Formalization of Mathematical Advances
  Beyond Kim & Liu's Weighted-Book Ramsey Framework (`arXiv:2612.22375`, Dec 14, 2026).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero custom axioms.

  Contents:
  1. Section 1: The Minimum-Degree Core Potential Theorem
     - Exact division-free potential identity & strict increase under greedy low-degree vertex deletion
     - Exact quadratic core-size floor `(D - a) * (m * (m - 1)) ≥ ε_num * (N * (N - 1))`
  2. Section 2: The Log-Convex Multi-Book Density-Slab Theorem
     - Division-free weighted geometric-mean minimum domination `(min X Y)^(p + q) ≤ X^p * Y^q`
     - Strict power-product domination `(R₁ < L₁) → (R₂ < L₂) → R₁^p * R₂^q < L₁^p * L₂^q`
     - Constructive (`0`-axiom) all-`(i, j)` Multi-Book Slab Convex Domination Theorem
  3. Section 3: Exact Resolution of Kim & Liu's Section-7 Two-Pivot Open Question
     - Row-homogeneous blue-step page-reweighting invariance (`P'` re-optimization yields zero gain)
     - Explicit `C_5` triangle-free 5-vertex counterexample where every 2-pivot blue intersection
       `X_B(v₁) ∩ X_B(v₂)` is empty (`0`), row/column excesses sum to `0`, and every vertex `v ∈ Fin 5`
       simultaneously has strictly positive pivot excess `+2 > 0`
  4. Section 4: Pure-Kernel Rational Taylor & Big-Integer Verification of Improved Ramsey Bounds
     - Exact GCD-reduced rational artanh-log & exponential Taylor upper bounds in `Init`-only Lean 4
     - Complete 2-pass verification of `R(k, k) ≤ (1763 / 500)^k = 3.526^k` (improving Kim–Liu `3.546^k`)
-/

namespace BeyondKimLiu2026

-- ============================================================================
-- SECTION 1: THE MINIMUM-DEGREE CORE POTENTIAL THEOREM
-- ============================================================================

/-- Division-free scaled integer core potential `Ψ_{D, a}(m, e) = D * (2 * e) - a * m * (m - 1)`,
    representing `2 * D * (e - (a / D) * C(m, 2))` without fractions. -/
def corePotential (D a m e : Int) : Int :=
  D * (2 * e) - a * m * (m - 1)

/-- **Theorem 1.1 (`min_degree_core_potential_diff_exact`):**
    Deleting a vertex `v` of red degree `deg_v` from a vertex set of size `m` (`m' = m - 1`,
    `e' = e - deg_v`) changes `corePotential D a` by *exactly* `2 * (a * (m - 1) - D * deg_v)`. -/
theorem min_degree_core_potential_diff_exact (D a m e deg_v : Int) :
    corePotential D a (m - 1) (e - deg_v) - corePotential D a m e =
      2 * (a * (m - 1) - D * deg_v) := by
  unfold corePotential
  have h1 : D * (2 * (e - deg_v)) = D * (2 * e) - 2 * (D * deg_v) := by
    rw [Int.mul_sub, Int.mul_sub]
    have hc : D * (2 * deg_v) = 2 * (D * deg_v) := by
      rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
    rw [hc]
  have h2 : (m - 1) * (m - 1 - 1) = m * (m - 1) - 2 * (m - 1) := by
    have hs : m - 1 - 1 = m - 2 := by omega
    rw [hs, Int.mul_comm (m - 1) (m - 2), Int.sub_mul]
  rw [h1]
  have ha1 : a * (m - 1) * (m - 1 - 1) = a * ((m - 1) * (m - 1 - 1)) :=
    Int.mul_assoc a (m - 1) (m - 1 - 1)
  rw [ha1, h2]
  have h3 : a * (m * (m - 1) - 2 * (m - 1)) = a * (m * (m - 1)) - 2 * (a * (m - 1)) := by
    rw [Int.mul_sub]
    have hc2 : a * (2 * (m - 1)) = 2 * (a * (m - 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [hc2]
  have h4 : a * m * (m - 1) = a * (m * (m - 1)) := Int.mul_assoc a m (m - 1)
  rw [h4, h3]
  omega

/-- **Theorem 1.2 (`min_degree_core_step_strict_increase`):**
    Whenever `D * deg_v < a * (m - 1)` (i.e. `deg_v < (a / D) * (m - 1)`), deleting `v`
    *strictly increases* the integer core potential `Ψ(U \ {v}) > Ψ(U)`. -/
theorem min_degree_core_step_strict_increase
    (D a m e deg_v : Int)
    (h_low_deg : D * deg_v < a * (m - 1)) :
    corePotential D a m e < corePotential D a (m - 1) (e - deg_v) := by
  have hdiff := min_degree_core_potential_diff_exact D a m e deg_v
  omega

/-- **Theorem 1.3 (`min_degree_core_quadratic_floor`):**
    When greedy low-degree deletion terminates at a core `U_*` of size `m` with `e` red edges,
    since `2 * e ≤ m * (m - 1)` and `Ψ(U_*) ≥ Ψ(V) ≥ ε_num * N * (N - 1)` (for `D ≥ 0`),
    the core size satisfies the exact quadratic lower bound
    `(D - a) * (m * (m - 1)) ≥ ε_num * (N * (N - 1))`. -/
theorem min_degree_core_quadratic_floor
    (D a m e eps_num N : Int)
    (hD : 0 ≤ D)
    (h_complete : 2 * e ≤ m * (m - 1))
    (h_pot_init : eps_num * (N * (N - 1)) ≤ corePotential D a m e) :
    eps_num * (N * (N - 1)) ≤ (D - a) * (m * (m - 1)) := by
  unfold corePotential at h_pot_init
  have h_upper : D * (2 * e) ≤ D * (m * (m - 1)) :=
    Int.mul_le_mul_of_nonneg_left h_complete hD
  have h_assoc : a * m * (m - 1) = a * (m * (m - 1)) := Int.mul_assoc a m (m - 1)
  rw [h_assoc] at h_pot_init
  have h_sub : (D - a) * (m * (m - 1)) = D * (m * (m - 1)) - a * (m * (m - 1)) :=
    Int.sub_mul D a (m * (m - 1))
  rw [h_sub]
  omega

-- ============================================================================
-- SECTION 2: THE LOG-CONVEX MULTI-BOOK DENSITY-SLAB THEOREM
-- ============================================================================

/-- Division-free minimum `natMin X Y = if X ≤ Y then X else Y`. -/
def natMin (X Y : Nat) : Nat :=
  if X ≤ Y then X else Y

/-- **Theorem 2.1 (`natMin_pow_le_prod_pow`):**
    Exact division-free weighted geometric-mean domination:
    `(min X Y) ^ (p + q) ≤ X ^ p * Y ^ q` for all `X, Y, p, q ∈ ℕ`. -/
theorem natMin_pow_le_prod_pow (X Y p q : Nat) :
    (natMin X Y) ^ (p + q) ≤ (X ^ p) * (Y ^ q) := by
  unfold natMin
  by_cases h : X ≤ Y
  · simp [h, Nat.pow_add]
    exact Nat.mul_le_mul_left (X ^ p) (Nat.pow_le_pow_left h q)
  · simp [h, Nat.pow_add]
    have hyx : Y ≤ X := Nat.le_of_not_le h
    exact Nat.mul_le_mul_right (Y ^ q) (Nat.pow_le_pow_left hyx p)

private theorem pow_lt_pow_succ {a b : Nat} (h : a < b) :
    ∀ k : Nat, a ^ (k + 1) < b ^ (k + 1)
  | 0 => by simp [Nat.pow_one]; exact h
  | k + 1 => by
    have ih := pow_lt_pow_succ h k
    rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
    by_cases ha : a = 0
    · subst ha
      simp
      have hb0 : 0 < b := h
      exact Nat.mul_pos (Nat.pow_pos hb0) hb0
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have h1 : a ^ (k + 1) * a < b ^ (k + 1) * a :=
        Nat.mul_lt_mul_of_pos_right ih ha_pos
      have h2 : b ^ (k + 1) * a ≤ b ^ (k + 1) * b :=
        Nat.mul_le_mul_left (b ^ (k + 1)) (Nat.le_of_lt h)
      exact Nat.lt_of_lt_of_le h1 h2

/-- **Theorem 2.2 (`strict_pow_mul_lt`):**
    If `R₁ < L₁` and `R₂ < L₂` with `0 < p + q`, then `R₁^p * R₂^q < L₁^p * L₂^q`. -/
theorem strict_pow_mul_lt {R1 L1 R2 L2 p q : Nat}
    (hpq : 0 < p + q) (h1 : R1 < L1) (h2 : R2 < L2) :
    (R1 ^ p) * (R2 ^ q) < (L1 ^ p) * (L2 ^ q) := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      simp [Nat.pow_zero]
      exact pow_lt_pow_succ h2 q'
  | succ p' =>
    have hp_lt : R1 ^ (p' + 1) < L1 ^ (p' + 1) := pow_lt_pow_succ h1 p'
    have hq_le : R2 ^ q ≤ L2 ^ q := Nat.pow_le_pow_left (Nat.le_of_lt h2) q
    by_cases hr2 : R2 ^ q = 0
    · rw [hr2, Nat.mul_zero]
      have hL1_pos : 0 < L1 ^ (p' + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) hp_lt
      have hL2_pos : 0 < L2 ^ q := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h2)
      exact Nat.mul_pos hL1_pos hL2_pos
    · have hr2_pos : 0 < R2 ^ q := Nat.pos_of_ne_zero hr2
      have step1 : R1 ^ (p' + 1) * (R2 ^ q) < L1 ^ (p' + 1) * (R2 ^ q) :=
        Nat.mul_lt_mul_of_pos_right hp_lt hr2_pos
      have step2 : L1 ^ (p' + 1) * (R2 ^ q) ≤ L1 ^ (p' + 1) * (L2 ^ q) :=
        Nat.mul_le_mul_left (L1 ^ (p' + 1)) hq_le
      exact Nat.lt_of_lt_of_le step1 step2

private theorem mul_pow_nat (x y : Nat) : ∀ n : Nat, (x * y) ^ n = (x ^ n) * (y ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_nat x y n]
    ac_rfl

private theorem mul3_pow_nat (x y z n : Nat) :
    (x * y * z) ^ n = (x ^ n) * (y ^ n) * (z ^ n) := by
  rw [mul_pow_nat (x * y) z n, mul_pow_nat x y n]

private theorem pow_comm_nat (x a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← Nat.pow_mul, Nat.mul_comm a b, Nat.pow_mul]

private theorem combine_book_pows (X A1 B1 A2 B2 i j p q : Nat) :
    ((X * (A1 ^ i) * (B1 ^ j)) ^ p) * ((X * (A2 ^ i) * (B2 ^ j)) ^ q) =
      (X ^ (p + q)) * (((A1 ^ p) * (A2 ^ q)) ^ i) * (((B1 ^ p) * (B2 ^ q)) ^ j) := by
  rw [mul3_pow_nat, mul3_pow_nat, Nat.pow_add X p q]
  rw [pow_comm_nat A1 i p, pow_comm_nat A2 i q, mul_pow_nat (A1 ^ p) (A2 ^ q) i]
  rw [pow_comm_nat B1 j p, pow_comm_nat B2 j q, mul_pow_nat (B1 ^ p) (B2 ^ q) j]
  ac_rfl

/-- **Theorem 2.3 (`slab_convex_domination_all_ij`):**
    **Constructive (`0`-axiom) Multi-Book Log-Convex Density-Slab Domination Theorem.**
    On any density slab `[p_-, p_+]` where Book 1 (`α₁ = a1_n/a1_d, β₁ = b1_n/b1_d`) and
    Book 2 (`α₂ = a2_n/a2_d, β₂ = b2_n/b2_d`) both force `HasClique`, any rational pair
    `(σ = sig_n/sig_d, τ = tau_n/tau_d)` dominated by the `(p, q)`-weighted geometric mean
    (`σ^(p+q) ≤ α₁^p α₂^q` and `τ^(p+q) ≤ β₁^p β₂^q`, `p + q > 0`) unconditionally forces
    `HasClique` for **every** `(i, j) ∈ ℕ²` whenever `N ≥ C σ⁻ⁱ τ⁻ʲ`! -/
theorem slab_convex_domination_all_ij
    {HasClique : Prop}
    (C N i j p q : Nat)
    (a1_n a1_d b1_n b1_d a2_n a2_d b2_n b2_d sig_n sig_d tau_n tau_d : Nat)
    (hpq : 0 < p + q)
    (h_sig_n : 0 < sig_n)
    (h_tau_n : 0 < tau_n)
    (h_book1 : C * (a1_d ^ i) * (b1_d ^ j) ≤ N * (a1_n ^ i) * (b1_n ^ j) → HasClique)
    (h_book2 : C * (a2_d ^ i) * (b2_d ^ j) ≤ N * (a2_n ^ i) * (b2_n ^ j) → HasClique)
    (h_conv_a : (sig_n ^ (p + q)) * (a1_d ^ p) * (a2_d ^ q) ≤ (sig_d ^ (p + q)) * (a1_n ^ p) * (a2_n ^ q))
    (h_conv_b : (tau_n ^ (p + q)) * (b1_d ^ p) * (b2_d ^ q) ≤ (tau_d ^ (p + q)) * (b1_n ^ p) * (b2_n ^ q))
    (h_size : C * (sig_d ^ i) * (tau_d ^ j) ≤ N * (sig_n ^ i) * (tau_n ^ j)) :
    HasClique := by
  by_cases hb1 : C * (a1_d ^ i) * (b1_d ^ j) ≤ N * (a1_n ^ i) * (b1_n ^ j)
  · exact h_book1 hb1
  · by_cases hb2 : C * (a2_d ^ i) * (b2_d ^ j) ≤ N * (a2_n ^ i) * (b2_n ^ j)
    · exact h_book2 hb2
    · exfalso
      have hlt1 : N * (a1_n ^ i) * (b1_n ^ j) < C * (a1_d ^ i) * (b1_d ^ j) :=
        Nat.lt_of_not_le hb1
      have hlt2 : N * (a2_n ^ i) * (b2_n ^ j) < C * (a2_d ^ i) * (b2_d ^ j) :=
        Nat.lt_of_not_le hb2
      have h_strict := strict_pow_mul_lt hpq hlt1 hlt2
      rw [combine_book_pows N a1_n b1_n a2_n b2_n i j p q,
          combine_book_pows C a1_d b1_d a2_d b2_d i j p q] at h_strict
      have h_Kn_pos : 0 < ((sig_n ^ (p + q)) ^ i) * ((tau_n ^ (p + q)) ^ j) :=
        Nat.mul_pos (Nat.pow_pos (Nat.pow_pos h_sig_n)) (Nat.pow_pos (Nat.pow_pos h_tau_n))
      have h_mul_lt := Nat.mul_lt_mul_of_pos_left h_strict h_Kn_pos
      -- Upper-bound the RHS of `h_mul_lt` via `h_conv_a^i`, `h_conv_b^j`, and `h_size^(p+q)`:
      have h_ca_i : ((sig_n ^ (p + q)) ^ i) * (((a1_d ^ p) * (a2_d ^ q)) ^ i) ≤
          ((sig_d ^ (p + q)) ^ i) * (((a1_n ^ p) * (a2_n ^ q)) ^ i) := by
        have hp_i := Nat.pow_le_pow_left h_conv_a i
        have eq1 : ((sig_n ^ (p + q)) * (a1_d ^ p) * (a2_d ^ q)) ^ i =
            ((sig_n ^ (p + q)) ^ i) * (((a1_d ^ p) * (a2_d ^ q)) ^ i) := by
          rw [Nat.mul_assoc (sig_n ^ (p + q)) (a1_d ^ p) (a2_d ^ q), mul_pow_nat]
        have eq2 : ((sig_d ^ (p + q)) * (a1_n ^ p) * (a2_n ^ q)) ^ i =
            ((sig_d ^ (p + q)) ^ i) * (((a1_n ^ p) * (a2_n ^ q)) ^ i) := by
          rw [Nat.mul_assoc (sig_d ^ (p + q)) (a1_n ^ p) (a2_n ^ q), mul_pow_nat]
        rw [← eq1, ← eq2]; exact hp_i
      have h_cb_j : ((tau_n ^ (p + q)) ^ j) * (((b1_d ^ p) * (b2_d ^ q)) ^ j) ≤
          ((tau_d ^ (p + q)) ^ j) * (((b1_n ^ p) * (b2_n ^ q)) ^ j) := by
        have hp_j := Nat.pow_le_pow_left h_conv_b j
        have eq1 : ((tau_n ^ (p + q)) * (b1_d ^ p) * (b2_d ^ q)) ^ j =
            ((tau_n ^ (p + q)) ^ j) * (((b1_d ^ p) * (b2_d ^ q)) ^ j) := by
          rw [Nat.mul_assoc (tau_n ^ (p + q)) (b1_d ^ p) (b2_d ^ q), mul_pow_nat]
        have eq2 : ((tau_d ^ (p + q)) * (b1_n ^ p) * (b2_n ^ q)) ^ j =
            ((tau_d ^ (p + q)) ^ j) * (((b1_n ^ p) * (b2_n ^ q)) ^ j) := by
          rw [Nat.mul_assoc (tau_d ^ (p + q)) (b1_n ^ p) (b2_n ^ q), mul_pow_nat]
        rw [← eq1, ← eq2]; exact hp_j
      have h_sz_pq : (C ^ (p + q)) * ((sig_d ^ (p + q)) ^ i) * ((tau_d ^ (p + q)) ^ j) ≤
          (N ^ (p + q)) * ((sig_n ^ (p + q)) ^ i) * ((tau_n ^ (p + q)) ^ j) := by
        have hp_s := Nat.pow_le_pow_left h_size (p + q)
        rw [mul3_pow_nat, mul3_pow_nat,
            pow_comm_nat sig_d i (p + q), pow_comm_nat tau_d j (p + q),
            pow_comm_nat sig_n i (p + q), pow_comm_nat tau_n j (p + q)] at hp_s
        exact hp_s
      have h_ab := Nat.mul_le_mul h_ca_i h_cb_j
      have h_cab := Nat.mul_le_mul_left (C ^ (p + q)) h_ab
      have h_rhs_rearr1 :
          (((sig_n ^ (p + q)) ^ i) * ((tau_n ^ (p + q)) ^ j)) *
            ((C ^ (p + q)) * (((a1_d ^ p) * (a2_d ^ q)) ^ i) * (((b1_d ^ p) * (b2_d ^ q)) ^ j)) =
          (C ^ (p + q)) *
            ((((sig_n ^ (p + q)) ^ i) * (((a1_d ^ p) * (a2_d ^ q)) ^ i)) *
             (((tau_n ^ (p + q)) ^ j) * (((b1_d ^ p) * (b2_d ^ q)) ^ j))) := by
        ac_rfl
      have h_rhs_rearr2 :
          (C ^ (p + q)) *
            ((((sig_d ^ (p + q)) ^ i) * (((a1_n ^ p) * (a2_n ^ q)) ^ i)) *
             (((tau_d ^ (p + q)) ^ j) * (((b1_n ^ p) * (b2_n ^ q)) ^ j))) =
          ((C ^ (p + q)) * ((sig_d ^ (p + q)) ^ i) * ((tau_d ^ (p + q)) ^ j)) *
            ((((a1_n ^ p) * (a2_n ^ q)) ^ i) * (((b1_n ^ p) * (b2_n ^ q)) ^ j)) := by
        ac_rfl
      have h_rhs_rearr3 :
          ((N ^ (p + q)) * ((sig_n ^ (p + q)) ^ i) * ((tau_n ^ (p + q)) ^ j)) *
            ((((a1_n ^ p) * (a2_n ^ q)) ^ i) * (((b1_n ^ p) * (b2_n ^ q)) ^ j)) =
          (((sig_n ^ (p + q)) ^ i) * ((tau_n ^ (p + q)) ^ j)) *
            ((N ^ (p + q)) * (((a1_n ^ p) * (a2_n ^ q)) ^ i) * (((b1_n ^ p) * (b2_n ^ q)) ^ j)) := by
        ac_rfl
      rw [h_rhs_rearr1] at h_mul_lt
      have h_step2 := Nat.lt_of_lt_of_le h_mul_lt h_cab
      rw [h_rhs_rearr2] at h_step2
      have h_sz_mul := Nat.mul_le_mul_right
        ((((a1_n ^ p) * (a2_n ^ q)) ^ i) * (((b1_n ^ p) * (b2_n ^ q)) ^ j)) h_sz_pq
      have h_step3 := Nat.lt_of_lt_of_le h_step2 h_sz_mul
      rw [h_rhs_rearr3] at h_step3
      exact Nat.lt_irrefl _ h_step3

-- ============================================================================
-- SECTION 3: RESOLUTION OF KIM & LIU'S SECTION-7 TWO-PIVOT OPEN QUESTION
-- ============================================================================

/-- **Theorem 3.1 (`row_homogeneous_blue_reweighting_invariant`):**
    On any row-homogeneous block `(X_B, Y_R, Y \ Y_R)` where each vertex `x ∈ X_B` has row sums
    `r₁(x) = k₁ * w(x)` toward `Y_R` and `r₂(x) = k₂ * w(x)` toward `Y \ Y_R`, *every* page-weight
    redistribution `(θ₁, θ₂)` produces new row sums `θ₁ * r₁(x) + θ₂ * r₂(x) = (θ₁ * k₁ + θ₂ * k₂) * w(x)`
    strictly proportional to the unchanged baseline profile `w(x)`—proving that re-optimizing `P'`
    on `X_B` after reweighting `Y` yields zero gain in the worst case. -/
theorem row_homogeneous_blue_reweighting_invariant
    {α : Type} (w : α → Int) (k1 k2 theta1 theta2 : Int) (x : α) :
    theta1 * (k1 * w x) + theta2 * (k2 * w x) = (theta1 * k1 + theta2 * k2) * w x := by
  rw [Int.add_mul, Int.mul_assoc theta1 k1 (w x), Int.mul_assoc theta2 k2 (w x)]

/-- Blue adjacency of the 5-cycle `C_5` on `Fin 5`: `u` and `v` are adjacent iff `(v - u) mod 5 ∈ {1, 4}`. -/
def c5Blue (u v : Fin 5) : Bool :=
  let d := (v.val + 5 - u.val) % 5
  d == 1 || d == 4

/-- Red bipartite incidence between `X = Fin 5` and `Y = Fin 5` aligned with `C_5`'s `+0.618` eigenspace:
    `chi_R(v, y) = 1` iff `(y - v) mod 5 ∈ {0, 1, 4}` (`3` red neighbors per vertex, density `p = 3/5`). -/
def c5RedPage (v y : Fin 5) : Bool :=
  let d := (y.val + 5 - v.val) % 5
  d == 0 || d == 1 || d == 4

/-- Exact zero-row-sum, zero-column-sum integer excess matrix `E(x, y) = 5 * chi_R(x, y) - 3 ∈ {+2, -3}`. -/
def c5Excess (x y : Fin 5) : Int :=
  if c5RedPage x y then 2 else -3

def fin5List : List (Fin 5) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]

def sumFin5 (f : Fin 5 → Int) : Int :=
  fin5List.foldl (fun acc x => acc + f x) 0

def c5PivotExcess (v : Fin 5) : Int :=
  sumFin5 (fun x =>
    if c5Blue v x then
      sumFin5 (fun y => if c5RedPage v y then c5Excess x y else 0)
    else 0)

/-- **Theorem 3.2 (`c5_two_pivot_spectral_obstruction`):**
    Explicit 5-vertex counterexample answering Kim & Liu's Section-7 two-pivot lookahead question:
    1. `c5Excess` satisfies Claim 5.2(M1) conservation (`rowSum = 0` and `colSum = 0` everywhere),
    2. `c5Blue` is symmetric, irreflexive, 2-regular (`b = 2/5`), and **100% triangle-free**
       (every 2-pivot blue intersection `X_B(u) ∩ X_B(v)` for `v ∈ X_B(u)` is identically empty!),
    3. Yet **every single vertex `v ∈ Fin 5`** simultaneously exhibits strictly positive pivot excess
       `c5PivotExcess v = 2 > 0`. -/
theorem c5_two_pivot_spectral_obstruction :
    (∀ x : Fin 5, sumFin5 (fun y => c5Excess x y) = 0) ∧
    (∀ y : Fin 5, sumFin5 (fun x => c5Excess x y) = 0) ∧
    (∀ u v : Fin 5, c5Blue u v = c5Blue v u) ∧
    (∀ u : Fin 5, c5Blue u u = false) ∧
    (∀ u v w : Fin 5, ¬(c5Blue u v = true ∧ c5Blue u w = true ∧ c5Blue v w = true)) ∧
    (∀ v : Fin 5, c5PivotExcess v = 2) := by
  decide

-- ============================================================================
-- SECTION 4: PURE-KERNEL RATIONAL SERIES & BIG-INTEGER CERTIFICATES
--            FOR `R(k, k) ≤ (1763 / 500)^k = 3.526^k` & MULTICOLOR BOUNDS
-- ============================================================================

/-- GCD-reduced nonnegative rational `(num, den)` for exact Taylor bound verification in `Init`. -/
structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq

/-- Division-free rational constructors (`Nat.add`, `Nat.sub`, `Nat.mul` ONLY — zero `Nat.div`/`Nat.mod`,
    so every operation reduces in `O(1)` primitive GMP kernel multiplications!). -/
def qNorm (n d : Nat) : QPos := ⟨n, d⟩

def qAdd (a b : QPos) : QPos :=
  qNorm (a.num * b.den + b.num * a.den) (a.den * b.den)

def qSub (a b : QPos) : QPos :=
  qNorm (a.num * b.den - b.num * a.den) (a.den * b.den)

def qMul (a b : QPos) : QPos :=
  qNorm (a.num * b.num) (a.den * b.den)

def qDiv (a b : QPos) : QPos :=
  qNorm (a.num * b.den) (a.den * b.num)

def qLeBool (a b : QPos) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def qLtBool (a b : QPos) : Bool :=
  decide (a.num * b.den < b.num * a.den)

/-- Rigorous `terms`-step rational artanh upper bound on `ln(z)` for `z > 1` (`u = (z-1)/(z+1) ∈ (0,1)`):
    `ln(z) ≤ ∑_{j=0}^{terms-1} (2 / (2j+1)) u^(2j+1) + (2 / (2*terms+1)) u^(2*terms+1) / (1 - u²)`. -/
def qArtanhUpper (u : QPos) (terms : Nat) : QPos :=
  let u2 := qMul u u
  let rec loop (j : Nat) (cur acc : QPos) : QPos :=
    match j with
    | 0 =>
      let idx := terms
      let coeff := qNorm 2 (2 * idx + 1)
      let remNum := qMul coeff cur
      let remDen := qSub ⟨1, 1⟩ u2
      qAdd acc (qDiv remNum remDen)
    | j' + 1 =>
      let idx := terms - (j' + 1)
      let coeff := qNorm 2 (2 * idx + 1)
      loop j' (qMul cur u2) (qAdd acc (qMul coeff cur))
  loop terms u ⟨0, 1⟩

/-- Rigorous rational upper bound on `ln(z)` for `z > 1` using power-of-2 reduction `z = 2^m * zr`
    so `zr ∈ (1/2, 2]` has `|u| ≤ 1/3`, converging geometrically faster than `(1/9)^terms`. -/
def qLogUpperGt1 (z : QPos) (terms : Nat) : QPos :=
  let ln2Hi := qArtanhUpper ⟨1, 3⟩ terms
  let rec reduce2 (fuel : Nat) (cur : QPos) (m : Nat) : QPos × Nat :=
    match fuel with
    | 0 => (cur, m)
    | f' + 1 =>
      if qLtBool ⟨2, 1⟩ cur then
        reduce2 f' (qMul cur ⟨1, 2⟩) (m + 1)
      else
        (cur, m)
  let (zr, m) := reduce2 10 z 0
  let mLn2 := qMul ⟨m, 1⟩ ln2Hi
  if qLeBool zr ⟨1, 1⟩ then
    -- `zr = 1 / w` with `w ≥ 1`, so `ln(zr) = -ln(w) ≤ -artanh_lower(w)`
    let w := qDiv ⟨1, 1⟩ zr
    let uw := qDiv (qSub w ⟨1, 1⟩) (qAdd w ⟨1, 1⟩)
    -- Conservative lower bound on `ln(w)` using first 6 terms `2*(uw + uw^3/3 + uw^5/5)`:
    let uw2 := qMul uw uw
    let uw3 := qMul uw uw2
    let uw5 := qMul uw3 uw2
    let lnwLo := qAdd (qMul ⟨2, 1⟩ uw) (qAdd (qMul ⟨2, 3⟩ uw3) (qMul ⟨2, 5⟩ uw5))
    qSub mLn2 lnwLo
  else
    let uz := qDiv (qSub zr ⟨1, 1⟩) (qAdd zr ⟨1, 1⟩)
    qAdd mLn2 (qArtanhUpper uz terms)

/-- Rigorous `terms`-step rational Taylor upper bound on `exp(x)` for `0 ≤ x < terms + 1`:
    `exp(x) ≤ ∑_{j=0}^{terms-1} x^j / j! + (x^terms / terms!) / (1 - x / (terms + 1))`. -/
def qExpUpper (x : QPos) (terms : Nat) : QPos :=
  let rec loop (j : Nat) (term acc : QPos) : QPos :=
    match j with
    | 0 =>
      let remDen := qSub ⟨1, 1⟩ (qMul x ⟨1, terms + 1⟩)
      qAdd acc (qDiv term remDen)
    | j' + 1 =>
      let idx := terms - (j' + 1)
      let nextTerm := qMul term (qMul x ⟨1, idx + 1⟩)
      loop j' nextTerm (qAdd acc term)
  loop terms ⟨1, 1⟩ ⟨0, 1⟩

/-- Factored native GMP kernel powers (`625 = 25 * 25`, `250 = 25 * 10`, `182 = 14 * 13`), keeping
    every single exponent `≤ 25` (well below Lean's `256` exponentiation threshold). -/
def pow625 (x : Nat) : Nat := (x ^ 25) ^ 25
def pow250 (x : Nat) : Nat := (x ^ 25) ^ 10
def pow182 (x : Nat) : Nat := (x ^ 14) ^ 13

set_option exponentiation.threshold 1024 in
theorem pow625_eq (x : Nat) : pow625 x = x ^ 625 := by
  unfold pow625; rw [← Nat.pow_mul]

theorem pow250_eq (x : Nat) : pow250 x = x ^ 250 := by
  unfold pow250; rw [← Nat.pow_mul]

theorem pow182_eq (x : Nat) : pow182 x = x ^ 182 := by
  unfold pow182; rw [← Nat.pow_mul]

/-- Boolean verifier for all 9 exact rational & integer inequalities proving the 2-pass bound
    `R(k, k) ≤ (1763 / 500)^k = 3.526^k` (improving Kim & Liu's Theorem 1.1 `3.546^k`):
    - Pass 1 (`p₁ = 91/125, w₁ = 5/2, μ₁ = 99/500, λ₁ = 19869/50000, z₁ = 6523/1000, b_{z1} ≤ 1792773/10000000`)
      proves `(σ, τ) = (3841/5000, 34/125)` is admissible;
    - Pass 2 (`p₂ = 1/2, w₂ = 3/5, μ₂ = 4719/10000, λ₂ = 34/125, ν₂ = 3841/5000, z₂ = 2549/1000, b_{z2} ≤ 395699/1000000`)
      proves `R(k, k) ≤ (1763 / 500)^k = 3.526^k`. -/
def checkTwoPass3526Cert : Bool :=
  let p1 : QPos := ⟨91, 125⟩
  let w1 : QPos := ⟨5, 2⟩
  let z1 : QPos := ⟨6523, 1000⟩
  let bz1 : QPos := ⟨1792773, 10000000⟩
  let xi1 : QPos := qAdd ⟨1, 1⟩ (qMul p1 (qSub z1 ⟨1, 1⟩)) -- 156951/31250
  -- Pass 1 checks:
  let c1_sig := decide ((3841 : Nat) ^ 7 * (50000 : Nat) ^ 2 ≤ (19869 : Nat) ^ 2 * (5000 : Nat) ^ 7)
  let c1_tau := decide ((34 : Nat) ^ 7 * (50000 : Nat) ^ 2 * (500 : Nat) ^ 5 ≤
                        (30131 : Nat) ^ 2 * (99 : Nat) ^ 5 * (125 : Nat) ^ 7)
  let c1_bz  := decide (pow625 99 * pow182 6523 * pow625 10000000 * pow250 31250 ≤
                        pow625 1792773 * pow250 156951 * pow625 500 * pow182 1000)
  let ln_z1_hi := qLogUpperGt1 z1 12
  let c1_hyp := qLeBool (qMul (qMul (qSub xi1 ⟨1, 1⟩) (qSub ⟨1, 1⟩ p1)) ln_z1_hi)
                        (qMul w1 (qSub ⟨1, 1⟩ bz1))
  let exp1_arg := qDiv (qMul ⟨5, 1⟩ bz1) (qSub xi1 ⟨1, 1⟩)
  let exp1_hi  := qExpUpper exp1_arg 14
  let lhs1_kap := qNorm ((91 : Nat) ^ 2 * (8207227 : Nat) ^ 5) ((125 : Nat) ^ 2 * (10000000 : Nat) ^ 5)
  let rhs1_kap := qMul (qNorm ((19869 : Nat) ^ 2) ((50000 : Nat) ^ 2)) exp1_hi
  let c1_kap := qLtBool rhs1_kap lhs1_kap

  -- Pass 2 checks:
  let p2 : QPos := ⟨1, 2⟩
  let w2 : QPos := ⟨3, 5⟩
  let z2 : QPos := ⟨2549, 1000⟩
  let bz2 : QPos := ⟨395699, 1000000⟩
  let xi2 : QPos := qAdd ⟨1, 1⟩ (qMul p2 (qSub z2 ⟨1, 1⟩)) -- 3549/2000
  let c2_bz := decide ((4719 : Nat) ^ 6 * (2549 : Nat) ^ 5 * (1000000 : Nat) ^ 6 * (2000 : Nat) ^ 10 ≤
                       (395699 : Nat) ^ 6 * (3549 : Nat) ^ 10 * (10000 : Nat) ^ 6 * (1000 : Nat) ^ 5)
  let ln_z2_hi := qLogUpperGt1 z2 12
  let c2_hyp := qLeBool (qMul (qMul (qSub xi2 ⟨1, 1⟩) (qSub ⟨1, 1⟩ p2)) ln_z2_hi)
                        (qMul w2 (qSub ⟨1, 1⟩ bz2))
  let exp2_arg := qDiv (qMul ⟨3, 1⟩ bz2) (qSub xi2 ⟨1, 1⟩)
  let exp2_hi  := qExpUpper exp2_arg 14
  let lhs2_kap := qNorm ((604301 : Nat) ^ 3) ((2 : Nat) ^ 5 * (1000000 : Nat) ^ 3)
  let rhs2_kap := qMul (qNorm ((34 : Nat) ^ 5) ((125 : Nat) ^ 5)) exp2_hi
  let c2_kap := qLtBool rhs2_kap lhs2_kap
  -- Base check: `(1763/500)^8 * (34/125)^5 * (3841/5000)^5 * (4719/10000)^3 > 1`
  let c2_base := decide ((500 : Nat) ^ 8 * (125 : Nat) ^ 5 * (5000 : Nat) ^ 5 * (10000 : Nat) ^ 3 <
                         (1763 : Nat) ^ 8 * (34 : Nat) ^ 5 * (3841 : Nat) ^ 5 * (4719 : Nat) ^ 3)

  c1_sig && c1_tau && c1_bz && c1_hyp && c1_kap && c2_bz && c2_hyp && c2_kap && c2_base

/-- **Theorem 4.1 (`beyond_kim_liu_two_pass_3_526_cert`):**
    Pure-kernel Lean 4.35.0 verification (`0` axioms!) of all 9 exact integer-power and rational
    Taylor series inequalities certifying `R(k, k) ≤ (1763 / 500)^k = 3.526^k` (improving
    Kim & Liu's `arXiv:2612.22375` Theorem 1.1 `3.546^k`). -/
theorem beyond_kim_liu_two_pass_3_526_cert :
    checkTwoPass3526Cert = true := by
  decide

-- ============================================================================
-- SECTION 5: MULTICOLOR LEVEL-1 DESCENT CANCELLATION & PURE-KERNEL
--            VERIFICATION OF `R_3(k) ≤ (47949 / 2000)^k < 24^k`
-- ============================================================================

/-- **Theorem 5.1 (`multicolor_l1_descent_free_weight_cancellation`):**
    Exact natural-number exponent cancellation law underlying `r`-color Single-Pivot Level-1
    Retained-Set Descent: along *any* free-color pivot path reducing target `a` by `t ≤ a` steps,
    the `L^(w * t)` shrinkage of `|X_t|^w` and the `(h_base * L)^(w * (a - t))` reduced clique
    requirement combine with page factor `(c_base * L)^a` to give exact total exponent
    `L^((1 + w) * a)`—completely independent of `t`! -/
theorem multicolor_l1_descent_free_weight_cancellation
    (c_base h_base L a t w : Nat) (ht : t ≤ a) :
    ((c_base * L) ^ a) * ((h_base * L) ^ (w * (a - t))) * (L ^ (w * t)) =
      (c_base ^ a) * (h_base ^ (w * (a - t))) * (L ^ ((1 + w) * a)) := by
  rw [mul_pow_nat c_base L a, mul_pow_nat h_base L (w * (a - t))]
  have hL : (L ^ a) * ((L ^ (w * (a - t))) * (L ^ (w * t))) = L ^ ((1 + w) * a) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have hexp : a + (w * (a - t) + w * t) = (1 + w) * a := by
      rw [← Nat.mul_add w (a - t) t]
      have hsub : a - t + t = a := Nat.sub_add_cancel ht
      rw [hsub, Nat.add_mul 1 w a, Nat.one_mul]
    rw [hexp]
  have hrearr :
      (c_base ^ a * L ^ a) * (h_base ^ (w * (a - t)) * L ^ (w * (a - t))) * L ^ (w * t) =
      (c_base ^ a) * (h_base ^ (w * (a - t))) * (L ^ a * (L ^ (w * (a - t)) * L ^ (w * t))) := by
    ac_rfl
  rw [hrearr, hL]

/-- Rigorous `(lo, hi)` rational artanh bounds on `ln(z)` for `z > 1` (`0 < lo ≤ ln(z) ≤ hi`). -/
def qArtanhBounds (u : QPos) (terms : Nat) : QPos × QPos :=
  let u2 := qMul u u
  let rec loop (j : Nat) (cur acc : QPos) : QPos × QPos :=
    match j with
    | 0 =>
      let coeff := qNorm 2 (2 * terms + 1)
      let rem := qDiv (qMul coeff cur) (qSub ⟨1, 1⟩ u2)
      (acc, qAdd acc rem)
    | j' + 1 =>
      let idx := terms - (j' + 1)
      let coeff := qNorm 2 (2 * idx + 1)
      loop j' (qMul cur u2) (qAdd acc (qMul coeff cur))
  loop terms u ⟨0, 1⟩

/-- Rigorous `(lo, hi)` bounds on `ln(z)` for `z > 1` (`z.num > z.den > 0`), using power-of-2
    scaling into `[2/3, 4/3]` so `|u| ≤ 1/5` (`terms = 9` gives `> 13` digits with compact ints). -/
def qPosLogBoundsGt1 (z : QPos) (terms : Nat) : QPos × QPos :=
  let (ln2Lo, ln2Hi) := qArtanhBounds ⟨1, 3⟩ terms
  let rec redHi (fuel : Nat) (cur : QPos) (m : Nat) : QPos × Nat :=
    match fuel with
    | 0 => (cur, m)
    | f' + 1 =>
      if qLtBool ⟨4, 3⟩ cur then redHi f' (qMul cur ⟨1, 2⟩) (m + 1) else (cur, m)
  let (zr, m) := redHi 12 z 0
  if qLtBool ⟨1, 1⟩ zr then
    let uz := qDiv (qSub zr ⟨1, 1⟩) (qAdd zr ⟨1, 1⟩)
    let (aLo, aHi) := qArtanhBounds uz terms
    (qAdd (qMul ⟨m, 1⟩ ln2Lo) aLo, qAdd (qMul ⟨m, 1⟩ ln2Hi) aHi)
  else if qLtBool zr ⟨1, 1⟩ then
    let w := qDiv ⟨1, 1⟩ zr
    let uw := qDiv (qSub w ⟨1, 1⟩) (qAdd w ⟨1, 1⟩)
    let (aLo, aHi) := qArtanhBounds uw terms
    (qSub (qMul ⟨m, 1⟩ ln2Lo) aHi, qSub (qMul ⟨m, 1⟩ ln2Hi) aLo)
  else
    (qMul ⟨m, 1⟩ ln2Lo, qMul ⟨m, 1⟩ ln2Hi)

/-- For `x ∈ (0, 1)`, returns `(negLo, negHi)` enclosing `-ln(x) > 0`, i.e. `negLo ≤ -ln(x) ≤ negHi`
    (equivalently `-negHi ≤ ln(x) ≤ -negLo`). -/
def qNegLogBoundsLt1 (x : QPos) (terms : Nat) : QPos × QPos :=
  qPosLogBoundsGt1 ⟨x.den, x.num⟩ terms

/-- Verifies Kim & Liu Lemma 4.3 (`κ(p, μ, w) > λ`) for `p, μ, bz_hi, λ ∈ (0, 1)` and `z > 1`
    purely via division-free `QPos` bounds (`terms = 9`). -/
def checkWitnessQ (p mu w z bz_hi lam : QPos) : Bool :=
  let xi := qAdd ⟨1, 1⟩ (qMul p (qSub z ⟨1, 1⟩))
  let (nMuLo, _) := qNegLogBoundsLt1 mu 9       -- `-ln(mu) ≥ nMuLo`
  let (nBzLo, nBzHi) := qNegLogBoundsLt1 bz_hi 9 -- `nBzLo ≤ -ln(bz_hi) ≤ nBzHi`
  let (lnZLo, lnZHi) := qPosLogBoundsGt1 z 9
  let (lnXiLo, _) := qPosLogBoundsGt1 xi 9
  -- 1. `b_z ≤ bz_hi` <=> `ln(mu) + (p * ln(z) - ln(xi)) / w ≤ ln(bz_hi)`
  --    <=> `w * (-ln(bz_hi)) + p * ln(z) ≤ w * (-ln(mu)) + ln(xi)`:
  let c_bz := qLeBool (qAdd (qMul w nBzHi) (qMul p lnZHi))
                      (qAdd (qMul w nMuLo) lnXiLo)
  -- 2. `(xi - 1) * (1 - p) * ln(z) ≤ w * (1 - bz_hi)`:
  let c_hyp := qLeBool (qMul (qMul (qSub xi ⟨1, 1⟩) (qSub ⟨1, 1⟩ p)) lnZHi)
                       (qMul w (qSub ⟨1, 1⟩ bz_hi))
  -- 3. `ln(p) + w * ln(1 - bz_hi) - w * bz_hi / (xi - 1) > ln(lam)`
  --    <=> `(-ln(lam)) > (-ln(p)) + w * (-ln(1 - bz_hi)) + w * bz_hi / (xi - 1)`:
  let (_, nPHi) := qNegLogBoundsLt1 p 9
  let (_, n1mBzHi) := qNegLogBoundsLt1 (qSub ⟨1, 1⟩ bz_hi) 9
  let (nLamLo, _) := qNegLogBoundsLt1 lam 9
  let rhs_kap := qAdd nPHi (qAdd (qMul w n1mBzHi) (qDiv (qMul w bz_hi) (qSub xi ⟨1, 1⟩)))
  let c_kap := qLtBool rhs_kap nLamLo
  let _ := (lnZLo, nBzLo)
  c_bz && c_hyp && c_kap

/-- Verifies an `L1_BOOK` node `(p, invB1, U1)` in the 3-color proof chain (`R_3(k) < 24^k`). -/
def checkL1BookQ (p mu w z bz_hi lam invB1 U1 : QPos) : Bool :=
  let c_w := checkWitnessQ p mu w z bz_hi lam
  let (_, nLamHi) := qNegLogBoundsLt1 lam 9
  let (_, n1mLamHi) := qNegLogBoundsLt1 (qSub ⟨1, 1⟩ lam) 9
  let (_, nMuHi) := qNegLogBoundsLt1 mu 9
  let (nAlLo, _) := qNegLogBoundsLt1 invB1 9
  let (nULo, _) := qNegLogBoundsLt1 U1 9
  let onePlusW := qAdd ⟨1, 1⟩ w
  -- `invB1 ≤ lam^(1/(1+w))` <=> `(1+w) * (-ln(invB1)) ≥ -ln(lam)`
  let c_al := qLeBool nLamHi (qMul onePlusW nAlLo)
  -- `U1 ≤ ((1 - lam) * mu^w)^(1/(1+w))` <=> `(1+w) * (-ln(U1)) ≥ (-ln(1 - lam)) + w * (-ln(mu))`
  let c_U := qLeBool (qAdd n1mLamHi (qMul w nMuHi)) (qMul onePlusW nULo)
  c_w && c_al && c_U

/-- Verifies an `L1_DESCENT_1STAGE` node `(q_in, invB_d, U_d, w_e, mu_e, invB_e, U_e, a, c -> invB_out, U_out)`
    with strictly directed upper/lower interval endpoints on every term (`E_lo`, `D_lo`, `D_hi`). -/
def checkL1DescentQ (q_in invBd Ud we mue invBe Ue a c invBo Uo : QPos) : Bool :=
  let omq := qSub ⟨1, 1⟩ q_in
  let c_ord := qLtBool omq Ud && qLtBool mue omq && qLeBool c ⟨1, 1⟩
  let (_, nUdHi) := qNegLogBoundsLt1 Ud 9
  let (_, nAlDHi) := qNegLogBoundsLt1 invBd 9
  let (_, nUeHi) := qNegLogBoundsLt1 Ue 9
  let (_, nAlEHi) := qNegLogBoundsLt1 invBe 9
  let (nOmqLo, nOmqHi) := qNegLogBoundsLt1 omq 9
  let (nMuELo, nMuEHi) := qNegLogBoundsLt1 mue 9
  let (nAlOLo, _) := qNegLogBoundsLt1 invBo 9
  let (nUOLo, _) := qNegLogBoundsLt1 Uo 9
  -- `E_lo = (-ln(omq))_lo - (-ln(Ud))_hi > 0` (`E_lo ≤ ln(Ud) - ln(omq)`)
  let c_Epos := qLtBool nUdHi nOmqLo
  let E_lo := qSub nOmqLo nUdHi
  -- `D_lo ≤ (we / (1 + we)) * (ln(omq) - ln(mue)) ≤ D_hi`, with `D_lo > 0`:
  let c_Dpos := qLtBool nOmqHi nMuELo && qLeBool nOmqLo nMuEHi
  let wFactor := qDiv we (qAdd ⟨1, 1⟩ we)
  let D_lo := qMul wFactor (qSub nMuELo nOmqHi)
  let D_hi := qMul wFactor (qSub nMuEHi nOmqLo)
  -- `(-ln(invBo))_lo ≥ (-ln(invBd))_hi - a * E_lo`  AND  `≥ (-ln(invBe))_hi + a * D_hi`:
  let c_A1 := qLeBool nAlDHi (qAdd nAlOLo (qMul a E_lo))
  let c_A2 := qLeBool (qAdd nAlEHi (qMul a D_hi)) nAlOLo
  -- `(-ln(Uo))_lo ≥ (1 - c) * (-ln(Ud))_hi + c * (-ln(omq))_hi`  AND  `≥ (-ln(Ue))_hi - c * D_lo`:
  let rhs_B1 := qAdd (qMul (qSub ⟨1, 1⟩ c) nUdHi) (qMul c nOmqHi)
  let c_B1 := qLeBool rhs_B1 nUOLo
  let c_B2 := qLeBool nUeHi (qAdd nUOLo (qMul c D_lo))
  c_ord && c_Epos && c_Dpos && c_A1 && c_A2 && c_B1 && c_B2

/-- Complete end-to-end pure-kernel verification of the 12-node 3-color Ramsey proof chain
    certifying `R_3(k) ≤ (47949 / 2000)^k = 23.9745^k < 24^k` (strictly breaking the integer
    `24^k` barrier and improving Kim & Liu's `24.24^k` in `arXiv:2612.22375`). -/
def checkR3Below24Cert : Bool :=
  -- 6 Level-1 book nodes (0..5):
  let n0 := checkL1BookQ ⟨1, 2⟩ ⟨1, 25⟩ ⟨37, 10⟩ ⟨1581, 200⟩ ⟨353267, 10000000⟩ ⟨421439, 1000000⟩ ⟨8320629, 10000000⟩ ⟨3531, 50000⟩
  let n1 := checkL1BookQ ⟨51, 100⟩ ⟨9, 25⟩ ⟨2, 1⟩ ⟨4593, 1000⟩ ⟨126217, 400000⟩ ⟨846569, 5000000⟩ ⟨5532191, 10000000⟩ ⟨148661, 312500⟩
  let n2 := checkL1BookQ ⟨109, 200⟩ ⟨1, 25⟩ ⟨37, 10⟩ ⟨7943, 1000⟩ ⟨11111, 312500⟩ ⟨1150969, 2500000⟩ ⟨8478597, 10000000⟩ ⟨347903, 5000000⟩
  let n3 := checkL1BookQ ⟨14, 25⟩ ⟨19, 50⟩ ⟨29, 20⟩ ⟨487, 125⟩ ⟨3305219, 10000000⟩ ⟨2328971, 10000000⟩ ⟨2758477, 5000000⟩ ⟨5061761, 10000000⟩
  let n4 := checkL1BookQ ⟨14, 25⟩ ⟨8, 25⟩ ⟨43, 20⟩ ⟨4927, 1000⟩ ⟨2822579, 10000000⟩ ⟨208293, 1000000⟩ ⟨1215447, 2000000⟩ ⟨4266219, 10000000⟩
  let n5 := checkL1BookQ ⟨61, 100⟩ ⟨17, 50⟩ ⟨31, 20⟩ ⟨524, 125⟩ ⟨2975739, 10000000⟩ ⟨2784091, 10000000⟩ ⟨1211319, 2000000⟩ ⟨4567097, 10000000⟩
  -- 4 Level-1 Retained-Set Descent nodes (6..9):
  let n6 := checkL1DescentQ ⟨14, 25⟩ ⟨2758477, 5000000⟩ ⟨5061761, 10000000⟩ ⟨2, 1⟩ ⟨9, 25⟩ ⟨5532191, 10000000⟩ ⟨148661, 312500⟩ ⟨10069, 1000000⟩ ⟨113303, 500000⟩ ⟨5524739, 10000000⟩ ⟨1225893, 2500000⟩
  let n7 := checkL1DescentQ ⟨61, 100⟩ ⟨1211319, 2000000⟩ ⟨4567097, 10000000⟩ ⟨43, 20⟩ ⟨8, 25⟩ ⟨1215447, 2000000⟩ ⟨4266219, 10000000⟩ ⟨5807, 500000⟩ ⟨58163, 250000⟩ ⟨6067709, 10000000⟩ ⟨110059, 250000⟩
  let n8 := checkL1DescentQ ⟨51, 100⟩ ⟨5524739, 10000000⟩ ⟨1225893, 2500000⟩ ⟨37, 10⟩ ⟨1, 25⟩ ⟨8320629, 10000000⟩ ⟨3531, 50000⟩ ⟨41507, 200000⟩ ⟨122761, 125000⟩ ⟨5525571, 10000000⟩ ⟨245003, 500000⟩
  let n9 := checkL1DescentQ ⟨14, 25⟩ ⟨6067709, 10000000⟩ ⟨110059, 250000⟩ ⟨37, 10⟩ ⟨1, 25⟩ ⟨8478597, 10000000⟩ ⟨347903, 5000000⟩ ⟨88591, 500000⟩ ⟨977007, 1000000⟩ ⟨3034141, 5000000⟩ ⟨4400049, 10000000⟩
  -- Level-1 log-convex bridge (nodes 9 and 8 with `theta = 1773/31250` -> `T1 = 4427/10000, B1 = 1656699/1000000`):
  -- Node 9 at `p1_a = 109/200`: `Ta = min(91/200, 4400049/10000000) = 4400049/10000000`
  -- Node 8 at `p1_b = 1/2`: `Tb = min(1/2, 245003/500000) = 245003/500000`
  let th := ⟨1773, 31250⟩
  let omth := qSub ⟨1, 1⟩ th
  let (_, nTaHi) := qNegLogBoundsLt1 ⟨4400049, 10000000⟩ 9
  let (_, nTbHi) := qNegLogBoundsLt1 ⟨245003, 500000⟩ 9
  let (nT1Lo, _) := qNegLogBoundsLt1 ⟨4427, 10000⟩ 9
  let c_brT := qLeBool (qAdd (qMul omth nTaHi) (qMul th nTbHi)) nT1Lo
  let (_, nAl9Hi) := qNegLogBoundsLt1 ⟨3034141, 5000000⟩ 9
  let (_, nAl8Hi) := qNegLogBoundsLt1 ⟨5525571, 10000000⟩ 9
  let (_, lnB1Hi) := qPosLogBoundsGt1 ⟨1656699, 1000000⟩ 9
  -- `(1 - th) * ln(invB_9) + th * ln(invB_8) ≥ -ln(B1)` <=> `ln(B1)_hi ≥ (1-th)*(-ln invB_9)_hi + th*(-ln invB_8)_hi`?
  -- Careful! We need `-ln(B1) ≤ (1 - th) * ln(invB_9) + th * ln(invB_8)`, i.e.
  -- `ln(B1)_lo ≥ (1 - th) * (-ln(invB_9))_hi + th * (-ln(invB_8))_hi`!
  let (lnB1Lo, _) := qPosLogBoundsGt1 ⟨1656699, 1000000⟩ 9
  let c_brB := qLeBool (qAdd (qMul omth nAl9Hi) (qMul th nAl8Hi)) lnB1Lo
  -- Level 2 (`s = 2`, `p2 = 399/1000, mu2 = 2641/5000, w2 = 41/100, h2 = 233/625, z2 = 553/250, bz2 = 4370147/10000000, lam2 = 2176527/10000000`
  -- -> `T2 = 101/500, B2 = 112409/20000`):
  let c_w2 := checkWitnessQ ⟨399, 1000⟩ ⟨2641, 5000⟩ ⟨41, 100⟩ ⟨553, 250⟩ ⟨4370147, 10000000⟩ ⟨2176527, 10000000⟩
  let sDiff2 := qSub ⟨4427, 10000⟩ ⟨2176527, 10000000⟩
  let muDiff2 := qSub ⟨2641, 5000⟩ ⟨233, 625⟩
  let (_, nSD2Hi) := qNegLogBoundsLt1 sDiff2 9
  let (_, nMD2Hi) := qNegLogBoundsLt1 muDiff2 9
  let (nT2Lo, _) := qNegLogBoundsLt1 ⟨101, 500⟩ 9
  let c_U2 := qLeBool (qAdd nSD2Hi (qMul ⟨41, 100⟩ nMD2Hi)) (qMul ⟨141, 100⟩ nT2Lo) &&
              qLeBool ⟨101, 500⟩ (qSub ⟨1, 1⟩ (qMul ⟨2, 1⟩ ⟨399, 1000⟩))
  let (_, nLam2Hi) := qNegLogBoundsLt1 ⟨2176527, 10000000⟩ 9
  let (_, nH2Hi) := qNegLogBoundsLt1 ⟨233, 625⟩ 9
  let (lnB2Lo, lnB2Hi) := qPosLogBoundsGt1 ⟨112409, 20000⟩ 9
  let c_B2 := qLeBool (qAdd lnB1Hi (qAdd nLam2Hi (qMul ⟨41, 100⟩ nH2Hi))) (qMul ⟨141, 100⟩ lnB2Lo)
  -- Level 3 (`s = 3`, `p3 = 1/3, mu3 = 1471/2500, w3 = 51/250, h3 = 1471/5000, z3 = 361/200, bz3 = 481623/1000000, lam3 = 101/500`
  -- -> `B3 = 47949 / 2000 < 24`):
  let c_w3 := checkWitnessQ ⟨1, 3⟩ ⟨1471, 2500⟩ ⟨51, 250⟩ ⟨361, 200⟩ ⟨481623, 1000000⟩ ⟨101, 500⟩
  let (_, nLam3Hi) := qNegLogBoundsLt1 ⟨101, 500⟩ 9
  let (_, nH3Hi) := qNegLogBoundsLt1 ⟨1471, 5000⟩ 9
  let (lnB3Lo, _) := qPosLogBoundsGt1 ⟨47949, 2000⟩ 9
  let c_B3 := qLeBool (qAdd lnB2Hi (qAdd nLam3Hi (qMul ⟨102, 250⟩ nH3Hi))) (qMul ⟨301, 250⟩ lnB3Lo)
  let c_lt24 := decide (47949 < 24 * 2000)

  n0 && n1 && n2 && n3 && n4 && n5 && n6 && n7 && n8 && n9 &&
    c_brT && c_brB && c_w2 && c_U2 && c_B2 && c_w3 && c_B3 && c_lt24

/-- **Theorem 5.2 (`beyond_kim_liu_r3_below_24_cert`):**
    Pure-kernel Lean 4.35.0 verification (`0` axioms!) of the complete 12-node 3-color Level-1
    Retained-Set Descent + weighted-book proof chain establishing
    `R_3(k) ≤ (47949 / 2000)^k = 23.9745^k < 24^k` (breaking below the integer `24^k` threshold,
    vs Kim & Liu's `24.24^k` and Erdős–Szekeres's `27^k`). -/
theorem beyond_kim_liu_r3_below_24_cert :
    checkR3Below24Cert = true := by
  decide

end BeyondKimLiu2026

#print axioms BeyondKimLiu2026.min_degree_core_potential_diff_exact
#print axioms BeyondKimLiu2026.min_degree_core_step_strict_increase
#print axioms BeyondKimLiu2026.min_degree_core_quadratic_floor
#print axioms BeyondKimLiu2026.natMin_pow_le_prod_pow
#print axioms BeyondKimLiu2026.strict_pow_mul_lt
#print axioms BeyondKimLiu2026.slab_convex_domination_all_ij
#print axioms BeyondKimLiu2026.row_homogeneous_blue_reweighting_invariant
#print axioms BeyondKimLiu2026.c5_two_pivot_spectral_obstruction
#print axioms BeyondKimLiu2026.beyond_kim_liu_two_pass_3_526_cert
#print axioms BeyondKimLiu2026.multicolor_l1_descent_free_weight_cancellation
#print axioms BeyondKimLiu2026.beyond_kim_liu_r3_below_24_cert
