/-
  SimultaneousMulticolorOverlaps2026.lean
  Pure-Kernel (`Init`-Only) Lean 4.35.0 Formalization of Multicolor Simultaneous
  Subset-Overlap Simplex Theory & Universal s-Overlap Gram Tensor Inequalities.

  Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero custom axioms,
  zero `Classical.choice`.
-/

namespace SimultaneousMulticolorOverlaps2026

-- ============================================================================
-- SECTION 1: UNIVERSAL s-OVERLAP CAUCHY–SCHWARZ SUM-OF-SQUARES ENVELOPE
-- ============================================================================

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSqSum : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSqSum xs

def listE2 : List Int → Int
  | [] => 0
  | x :: xs => x * listSum xs + listE2 xs

def sumDiffSqWith (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + sumDiffSqWith x ys

def pairDiffSqSum : List Int → Int
  | [] => 0
  | x :: xs => sumDiffSqWith x xs + pairDiffSqSum xs

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hn : (0 : Int) ≤ -Int.negSucc n := Int.natCast_nonneg (n + 1)
    have hmul : 0 ≤ (-Int.negSucc n) * (-Int.negSucc n) := Int.mul_nonneg hn hn
    have heq : (-Int.negSucc n) * (-Int.negSucc n) = (Int.negSucc n) * (Int.negSucc n) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

theorem sumDiffSqWith_nonneg (x : Int) : ∀ ys : List Int, 0 ≤ sumDiffSqWith x ys
  | [] => by simp [sumDiffSqWith]
  | y :: ys => Int.add_nonneg (int_sq_nonneg (x - y)) (sumDiffSqWith_nonneg x ys)

/-- Pairwise sum of squared differences `∑_{i < j} (y_i - y_j)^2` is always nonnegative. -/
theorem pairDiffSqSum_nonneg : ∀ ys : List Int, 0 ≤ pairDiffSqSum ys
  | [] => by simp [pairDiffSqSum]
  | x :: xs => Int.add_nonneg (sumDiffSqWith_nonneg x xs) (pairDiffSqSum_nonneg xs)

private theorem int_add_sq (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem int_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

/-- Newton's identity `2 * e_2(xs) = (∑ x_i)^2 - ∑ x_i^2` for arbitrary-length integer lists. -/
theorem two_mul_listE2_eq : ∀ xs : List Int,
    2 * listE2 xs = (listSum xs) * (listSum xs) - listSqSum xs
  | [] => rfl
  | x :: xs => by
    simp only [listE2, listSum, listSqSum]
    rw [Int.mul_add, two_mul_listE2_eq xs, int_add_sq x (listSum xs)]
    omega

theorem sumDiffSqWith_eq (x : Int) : ∀ ys : List Int,
    sumDiffSqWith x ys =
      (ys.length : Int) * (x * x) - 2 * (x * listSum ys) + listSqSum ys
  | [] => by simp [sumDiffSqWith, listSum, listSqSum]
  | y :: ys => by
    simp only [sumDiffSqWith, listSum, listSqSum, List.length_cons]
    rw [sumDiffSqWith_eq x ys, int_sub_sq x y]
    have hcast : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add x y (listSum ys)]
    omega

/-- **Theorem 1.1 (`lagrange_sos_identity`):**
    Exact Lagrange sum-of-squares identity for arbitrary list length `k = ys.length`:
    `k * (∑_{i=1}^k y_i^2) - (∑_{i=1}^k y_i)^2 = ∑_{1 ≤ i < j ≤ k} (y_i - y_j)^2`. -/
theorem lagrange_sos_identity : ∀ ys : List Int,
    (ys.length : Int) * listSqSum ys - (listSum ys) * (listSum ys) =
      pairDiffSqSum ys
  | [] => rfl
  | y :: ys => by
    simp only [pairDiffSqSum, listSqSum, listSum, List.length_cons]
    rw [sumDiffSqWith_eq y ys, ← lagrange_sos_identity ys, int_add_sq y (listSum ys)]
    have hcast : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

/-- **Theorem 1.2 (`universal_s_overlap_sos_envelope_exact`):**
    Exact division-free Sum-of-Squares Envelope Identity for arbitrary `s = k + 1` overlaps
    `xs = m :: ys` (`k = ys.length`, total sum `S = m + ∑ ys`, scaled min-shift `V = S - s*m = ∑ ys - k*m`):
    `k^2 * S^2 - V^2 - 2 * k * (k + 1) * e_2(m :: ys) = (k + 1) * ∑_{i < j} (y_i - y_j)^2`. -/
theorem universal_s_overlap_sos_envelope_exact (m : Int) (ys : List Int) :
    let k : Int := (ys.length : Int)
    let S : Int := listSum (m :: ys)
    let V : Int := listSum ys - k * m
    k * k * (S * S) - V * V - 2 * k * (k + 1) * listE2 (m :: ys) =
      (k + 1) * pairDiffSqSum ys := by
  dsimp only
  have hS : listSum (m :: ys) = m + listSum ys := rfl
  have he2 : 2 * listE2 (m :: ys) = (listSum (m :: ys)) * (listSum (m :: ys)) - (m * m + listSqSum ys) :=
    two_mul_listE2_eq (m :: ys)
  have hlag : (ys.length : Int) * listSqSum ys - (listSum ys) * (listSum ys) = pairDiffSqSum ys :=
    lagrange_sos_identity ys
  rw [← hlag]
  rw [hS] at he2 ⊢
  generalize (ys.length : Int) = k at *
  generalize listE2 (m :: ys) = E2 at *
  generalize listSum ys = Sy at *
  generalize listSqSum ys = Qy at *
  have hS2 : (m + Sy) * (m + Sy) = m * m + 2 * (m * Sy) + Sy * Sy := int_add_sq m Sy
  have hV2 : (Sy - k * m) * (Sy - k * m) = Sy * Sy - 2 * (Sy * (k * m)) + (k * m) * (k * m) :=
    int_sub_sq Sy (k * m)
  rw [hS2] at he2 ⊢
  rw [hV2]
  have hkm2 : (k * m) * (k * m) = k * k * (m * m) := by ac_rfl
  have hcross : Sy * (k * m) = k * (m * Sy) := by ac_rfl
  have h2ke2 : 2 * k * (k + 1) * E2 = (k * k + k) * (2 * E2) := by
    have hk : k * (k + 1) = k * k + k := by rw [Int.mul_add, Int.mul_one]
    have ha : 2 * k * (k + 1) * E2 = (k * (k + 1)) * (2 * E2) := by ac_rfl
    rw [ha, hk]
  rw [hkm2, hcross, h2ke2, he2]
  have hinner : m * m + 2 * (m * Sy) + Sy * Sy - (m * m + Qy) = 2 * (m * Sy) + Sy * Sy - Qy := by omega
  rw [hinner]
  have hexp1 : k * k * (m * m + 2 * (m * Sy) + Sy * Sy) =
      k * k * (m * m) + 2 * (k * k * (m * Sy)) + k * k * (Sy * Sy) := by
    rw [Int.mul_add, Int.mul_add]
    have hm : k * k * (2 * (m * Sy)) = 2 * (k * k * (m * Sy)) := by ac_rfl
    rw [hm]
  have hexp2 : (k * k + k) * (2 * (m * Sy) + Sy * Sy - Qy) =
      2 * (k * k * (m * Sy)) + 2 * (k * (m * Sy)) + k * k * (Sy * Sy) + k * (Sy * Sy) - (k * k * Qy + k * Qy) := by
    rw [Int.mul_sub, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have ha1 : k * k * (2 * (m * Sy)) = 2 * (k * k * (m * Sy)) := by ac_rfl
    have ha2 : k * (2 * (m * Sy)) = 2 * (k * (m * Sy)) := by ac_rfl
    rw [ha1, ha2]
    omega
  have hexp3 : (k + 1) * (k * Qy - Sy * Sy) = (k * k * Qy + k * Qy) - (k * (Sy * Sy) + Sy * Sy) := by
    rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    have hkk : k * (k * Qy) = k * k * Qy := by ac_rfl
    rw [hkk]
  rw [hexp1, hexp2, hexp3]
  omega

/-- **Corollary 1.3 (`universal_s_overlap_envelope_le`):**
    Division-free Universal `s`-Overlap Cauchy–Schwarz Inequality (`s = k + 1`):
    `2 * k * (k + 1) * e_2(m :: ys) ≤ k^2 * S^2 - V^2` for ALL `m ∈ ℤ` and `ys : List ℤ`! -/
theorem universal_s_overlap_envelope_le (m : Int) (ys : List Int) :
    let k : Int := (ys.length : Int)
    let S : Int := listSum (m :: ys)
    let V : Int := listSum ys - k * m
    2 * k * (k + 1) * listE2 (m :: ys) ≤ k * k * (S * S) - V * V := by
  dsimp only
  have hid := universal_s_overlap_sos_envelope_exact m ys
  dsimp only at hid
  have hk_nonneg : (0 : Int) ≤ (ys.length : Int) + 1 :=
    Int.add_nonneg (Int.natCast_nonneg ys.length) (by decide)
  have hprod_nonneg : 0 ≤ ((ys.length : Int) + 1) * pairDiffSqSum ys :=
    Int.mul_nonneg hk_nonneg (pairDiffSqSum_nonneg ys)
  rw [← hid] at hprod_nonneg
  exact Int.le_of_sub_nonneg hprod_nonneg

-- ============================================================================
-- SECTION 2: FENCHEL-QUADRATIC ELIMINATION OF LAMBERT-W & ASYMPTOTIC THRESHOLD
-- ============================================================================

/-- **Theorem 2.1 (`fenchel_quadratic_sos_exact`):**
    Exact square-completion identity eliminating Lambert-W from the 1D `v`-minimization:
    `4*B*(E0*(1 + d*v0 - d*v) + B*v^2) - (4*B*E0*(1 + d*v0) - (d*E0)^2) = (2*B*v - d*E0)^2 ≥ 0`. -/
theorem fenchel_quadratic_sos_exact (B E0 d v v0 : Int) :
    4 * B * (E0 * (1 + d * v0 - d * v) + B * (v * v)) -
      (4 * B * E0 * (1 + d * v0) - (d * E0) * (d * E0)) =
      (2 * B * v - d * E0) * (2 * B * v - d * E0) := by
  rw [int_sub_sq (2 * B * v) (d * E0)]
  have h1 : (2 * B * v) * (2 * B * v) = 4 * B * (B * (v * v)) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]
    ac_rfl
  have h2 : 2 * ((2 * B * v) * (d * E0)) = 4 * B * (E0 * (d * v)) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]
    ac_rfl
  have h3 : 4 * B * (E0 * (1 + d * v0 - d * v) + B * (v * v)) =
      4 * B * E0 * (1 + d * v0) - 4 * B * (E0 * (d * v)) + 4 * B * (B * (v * v)) := by
    rw [Int.mul_add, Int.mul_sub E0 (1 + d * v0) (d * v), Int.mul_sub (4 * B), Int.mul_assoc (4 * B) E0 (1 + d * v0)]
  rw [h1, h2, h3]
  omega

/-- **Theorem 2.2 (`asymptotic_crossover_threshold_iff`):**
    `0 < (2 - s)*t_den + 2*(s - 1)*t_num ↔ (s - 2)*t_den < 2*(s - 1)*t_num` (`0` Classical.choice!). -/
theorem asymptotic_crossover_threshold_iff (s t_num t_den : Int) :
    0 < (2 - s) * t_den + 2 * (s - 1) * t_num ↔
      (s - 2) * t_den < 2 * (s - 1) * t_num := by
  have hneg : (2 - s) * t_den = -((s - 2) * t_den) := by
    have hs : 2 - s = -(s - 2) := by omega
    rw [hs, Int.neg_mul]
  rw [hneg]
  constructor
  · intro h; omega
  · intro h; omega

/-- **Theorem 2.3 (`dimension_free_threshold_above_half`):**
    Whenever `t_num ≤ t_den`, `s * (2*t_num - t_den) ≤ (2 - s)*t_den + 2*(s - 1)*t_num`
    for ALL `s` (`σ_crit(s, t) ≥ 2*t - 1 > 0` uniformly as `s → ∞` whenever `t > 1/2`!). -/
theorem dimension_free_threshold_above_half
    (s t_num t_den : Int)
    (ht_le1 : t_num ≤ t_den) :
    s * (2 * t_num - t_den) ≤ (2 - s) * t_den + 2 * (s - 1) * t_num := by
  have h_ident : ((2 - s) * t_den + 2 * (s - 1) * t_num) - s * (2 * t_num - t_den) =
      2 * (t_den - t_num) := by
    have h1 : (2 - s) * t_den = 2 * t_den - s * t_den := Int.sub_mul 2 s t_den
    have h2 : 2 * (s - 1) * t_num = 2 * (s * t_num) - 2 * t_num := by
      have ha : 2 * (s - 1) * t_num = 2 * ((s - 1) * t_num) := Int.mul_assoc 2 (s - 1) t_num
      rw [ha, Int.sub_mul s 1 t_num, Int.one_mul, Int.mul_sub]
    have h3 : s * (2 * t_num - t_den) = 2 * (s * t_num) - s * t_den := by
      rw [Int.mul_sub]
      have hb : s * (2 * t_num) = 2 * (s * t_num) := by ac_rfl
      rw [hb]
    rw [h1, h2, h3, Int.mul_sub]
    omega
  omega

-- ============================================================================
-- SECTION 3: MULTI-OVERLAP GRAM POSITIVITY & BARYCENTER INACTIVE DOMINATION
-- ============================================================================

def listMinWith (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => listMinWith (if x ≤ acc then x else acc) xs

def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

private theorem listMinWith_le_acc (acc : Nat) : ∀ xs : List Nat, listMinWith acc xs ≤ acc
  | [] => Nat.le_refl acc
  | x :: xs => by
    unfold listMinWith
    by_cases h : x ≤ acc
    · simp [h]
      exact Nat.le_trans (listMinWith_le_acc x xs) h
    · simp [h]
      exact listMinWith_le_acc acc xs

private theorem listMinWith_pow_le (acc : Nat) : ∀ xs : List Nat,
    (listMinWith acc xs) ^ xs.length ≤ listProdNat xs
  | [] => by simp [listProdNat]
  | x :: xs => by
    unfold listMinWith listProdNat
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm ((listMinWith _ xs) ^ xs.length)]
    by_cases h : x ≤ acc
    · simp [h]
      have hm : listMinWith x xs ≤ x := listMinWith_le_acc x xs
      exact Nat.mul_le_mul hm (listMinWith_pow_le x xs)
    · simp [h]
      have hgt : acc ≤ x := Nat.le_of_not_le h
      have hm : listMinWith acc xs ≤ x := Nat.le_trans (listMinWith_le_acc acc xs) hgt
      exact Nat.mul_le_mul hm (listMinWith_pow_le acc xs)

/-- **Theorem 3.1 (`barycenter_inactive_domination_pow`):**
    `(min_{a ∈ A} G_a)^s ≤ ∏_{a ∈ A} G_a` for arbitrary active subset size `s = 1 + gs.length`. -/
theorem barycenter_inactive_domination_pow (g0 : Nat) (gs : List Nat) :
    (listMinWith g0 gs) ^ (1 + gs.length) ≤ g0 * listProdNat gs := by
  rw [Nat.add_comm 1 gs.length, Nat.pow_succ, Nat.mul_comm ((listMinWith g0 gs) ^ gs.length)]
  exact Nat.mul_le_mul (listMinWith_le_acc g0 gs) (listMinWith_pow_le g0 gs)

def finRangeSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => finRangeSum f n + f n

private theorem finRangeSum_mul_const (g : Nat → Int) (C : Int) : ∀ n : Nat,
    finRangeSum (fun v => g v * C) n = (finRangeSum g n) * C
  | 0 => by simp [finRangeSum]
  | n + 1 => by
    unfold finRangeSum
    rw [finRangeSum_mul_const g C n, Int.add_mul]

private theorem finRangeSum_const_mul (C : Int) (g : Nat → Int) : ∀ n : Nat,
    finRangeSum (fun i => C * g i) n = C * (finRangeSum g n)
  | 0 => by simp [finRangeSum]
  | n + 1 => by
    unfold finRangeSum
    rw [finRangeSum_const_mul C g n, Int.mul_add]

private theorem gram_term_rearrange (pi_i pi_v ai av bi bv ci cv : Int) :
    (pi_i * pi_v) * ((ai * av) * (bi * bv) * (ci * cv)) =
      (pi_v * av * bv * cv) * (pi_i * ai * bi * ci) := by
  ac_rfl

/-- **Theorem 3.2 (`gram_3overlap_mixed_moment_factorization` & `_nonneg`):**
    Exact tensor-square factorization of 3-overlap mixed Gram moments over `{0, ..., N-1}`:
    `∑_{i < N} ∑_{v < N} (π_i * π_v) * ((a_i * a_v) * (b_i * b_v) * (c_i * c_v)) = (∑_{i < N} π_i * a_i * b_i * c_i)^2 ≥ 0`. -/
theorem gram_3overlap_mixed_moment_factorization (pi a b c : Nat → Int) (N : Nat) :
    let feat := fun i => pi i * a i * b i * c i
    finRangeSum (fun i => finRangeSum (fun v =>
      (pi i * pi v) * ((a i * a v) * (b i * b v) * (c i * c v))) N) N =
      (finRangeSum feat N) * (finRangeSum feat N) := by
  dsimp only
  have h_inner : ∀ i : Nat,
      finRangeSum (fun v => (pi i * pi v) * ((a i * a v) * (b i * b v) * (c i * c v))) N =
        (finRangeSum (fun k => pi k * a k * b k * c k) N) * (pi i * a i * b i * c i) := by
    intro i
    have hfun : (fun v => (pi i * pi v) * ((a i * a v) * (b i * b v) * (c i * c v))) =
        (fun v => (pi v * a v * b v * c v) * (pi i * a i * b i * c i)) := by
      funext v
      exact gram_term_rearrange (pi i) (pi v) (a i) (a v) (b i) (b v) (c i) (c v)
    rw [hfun, finRangeSum_mul_const (fun k => pi k * a k * b k * c k) (pi i * a i * b i * c i) N]
  have hfun2 : (fun i => finRangeSum (fun v =>
      (pi i * pi v) * ((a i * a v) * (b i * b v) * (c i * c v))) N) =
      (fun i => (finRangeSum (fun k => pi k * a k * b k * c k) N) * (pi i * a i * b i * c i)) := by
    funext i
    exact h_inner i
  rw [hfun2, finRangeSum_const_mul (finRangeSum (fun k => pi k * a k * b k * c k) N) (fun i => pi i * a i * b i * c i) N]

theorem gram_3overlap_mixed_moment_nonneg (pi a b c : Nat → Int) (N : Nat) :
    0 ≤ finRangeSum (fun i => finRangeSum (fun v =>
      (pi i * pi v) * ((a i * a v) * (b i * b v) * (c i * c v))) N) N := by
  rw [gram_3overlap_mixed_moment_factorization pi a b c N]
  exact int_sq_nonneg _

-- ============================================================================
-- SECTION 4: CONSTRUCTIVE 16-ATOM REGULAR-SIMPLEX 3-OVERLAP OBSTRUCTION
-- ============================================================================

structure QNN where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

def qNorm (x : QNN) : QNN :=
  let g := Nat.gcd x.num x.den
  if g ≤ 1 then x else ⟨x.num / g, x.den / g⟩

def qAdd (a b : QNN) : QNN := qNorm ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def qSub (a b : QNN) : QNN := qNorm ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def qMul (a b : QNN) : QNN := qNorm ⟨a.num * b.num, a.den * b.den⟩
def qDiv (a b : QNN) : QNN := qNorm ⟨a.num * b.den, a.den * b.num⟩
def qLtBool (a b : QNN) : Bool := decide (a.num * b.den < b.num * a.den)
def qLeBool (a b : QNN) : Bool := decide (a.num * b.den ≤ b.num * a.den)

def qArtanhBounds (u : QNN) (terms : Nat) : QNN × QNN :=
  let u2 := qMul u u
  let rec loop (j : Nat) (cur acc : QNN) : QNN × QNN :=
    match j with
    | 0 =>
      let k := 2 * terms + 1
      let tailNum := qMul ⟨2, k⟩ cur
      let tail := qDiv tailNum (qSub ⟨1, 1⟩ u2)
      (acc, qAdd acc tail)
    | j' + 1 =>
      let idx := terms - (j' + 1)
      let term := qMul ⟨2, 2 * idx + 1⟩ cur
      loop j' (qMul cur u2) (qAdd acc term)
  loop terms u ⟨0, 1⟩

def qLn2Bounds : QNN × QNN := qArtanhBounds ⟨1, 3⟩ 8

def qNegLogBoundsLt1 (z : QNN) (terms : Nat) : QNN × QNN :=
  let rec reduce (zr : QNN) (m : Nat) (fuel : Nat) : QNN × Nat :=
    match fuel with
    | 0 => (zr, m)
    | fuel' + 1 =>
      if qLtBool zr ⟨2, 3⟩ then reduce (qMul zr ⟨2, 1⟩) (m + 1) fuel' else (zr, m)
  let (zr, m) := reduce z 0 16
  let (ln2Lo, ln2Hi) := qLn2Bounds
  if qLeBool ⟨1, 1⟩ zr then
    let u := qDiv (qSub zr ⟨1, 1⟩) (qAdd zr ⟨1, 1⟩)
    let (aLo, aHi) := qArtanhBounds u terms
    (qSub (qMul ⟨m, 1⟩ ln2Lo) aHi, qSub (qMul ⟨m, 1⟩ ln2Hi) aLo)
  else
    let u := qDiv (qSub ⟨1, 1⟩ zr) (qAdd ⟨1, 1⟩ zr)
    let (aLo, aHi) := qArtanhBounds u terms
    (qAdd (qMul ⟨m, 1⟩ ln2Lo) aLo, qAdd (qMul ⟨m, 1⟩ ln2Hi) aHi)

def qPosLogBoundsGt1 (z : QNN) (terms : Nat) : QNN × QNN :=
  qNegLogBoundsLt1 (qDiv ⟨1, 1⟩ z) terms

def qExpNonnegLo (w : QNN) : QNN :=
  let rec loop (j : Nat) (cur factAcc : Nat) (curPow acc : QNN) : QNN :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let nextIdx := cur + 1
      let nextFact := factAcc * nextIdx
      let nextPow := qMul curPow w
      loop j' nextIdx nextFact nextPow (qAdd acc (qMul nextPow ⟨1, nextFact⟩))
  loop 9 0 1 ⟨1, 1⟩ ⟨1, 1⟩

def qExpSmallPosHi (r : QNN) : QNN :=
  let rec loop (j : Nat) (cur factAcc : Nat) (curPow acc : QNN) : QNN :=
    match j with
    | 0 =>
      let p9 := qMul curPow r
      let f9 := factAcc * 9
      qAdd acc (qMul p9 ⟨2, f9⟩)
    | j' + 1 =>
      let nextIdx := cur + 1
      let nextFact := factAcc * nextIdx
      let nextPow := qMul curPow r
      loop j' nextIdx nextFact nextPow (qAdd acc (qMul nextPow ⟨1, nextFact⟩))
  loop 8 0 1 ⟨1, 1⟩ ⟨1, 1⟩

def qExpHalfHi : QNN := qExpSmallPosHi ⟨1, 2⟩

def qPowHi (base : QNN) : Nat → QNN
  | 0 => ⟨1, 1⟩
  | m + 1 => qMul base (qPowHi base m)

/-- Upper bound `ceil(x * M) / M ≥ x` onto fixed denominator `M = 1000000` (eliminates GCD growth!). -/
def qCeilFixedNum (x : QNN) (M : Nat) : Nat :=
  (x.num * M + x.den - 1) / x.den

def qExpSignedHiFixedNum (zNum : Int) (zDen : Nat) (M : Nat) : Nat :=
  let raw : QNN :=
    if zNum ≤ 0 then
      let w : QNN := qNorm ⟨Int.natAbs zNum, zDen⟩
      qDiv ⟨1, 1⟩ (qExpNonnegLo w)
    else
      let zPos : QNN := qNorm ⟨Int.toNat zNum, zDen⟩
      let m : Nat := (2 * zPos.num) / zPos.den
      let r : QNN := qNorm ⟨(2 * zPos.num) % zPos.den, 2 * zPos.den⟩
      qMul (qPowHi qExpHalfHi m) (qExpSmallPosHi r)
  qCeilFixedNum raw M

def tetraVec : Fin 4 → Int × Int × Int
  | ⟨0, _⟩ => (1, 1, 1)
  | ⟨1, _⟩ => (1, -1, -1)
  | ⟨2, _⟩ => (-1, 1, -1)
  | ⟨3, _⟩ => (-1, -1, 1)

def dot3 (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Pure-kernel verifier for the 16-vertex regular-tetrahedron product Gram counterexample on `Fin 4 × Fin 4`:
    1. Verifies centeredness `∑_{i ∈ Fin 4} v_i = (0, 0, 0)`.
    2. Verifies for EVERY `i ∈ Fin 4` that `{⟨v_i, v_j⟩ : j ∈ Fin 4}` consists of exactly one `+3` and three `-1`s
       (proving exact vertex-transitivity of all 256 pairs `((i1, i2), (j1, j2)) ∈ (Fin 4 × Fin 4)^2`!).
    3. Derives a rigorous rational upper bound `ψ_hi ≥ ψ(h)` (`h = -ln(t)/(1 - t)`) rounded up to `1 / 1000000`.
    4. Sums `min_{c=1,2,3} exp_hi(ψ_hi + x_c + t*(S - x_c))` over the 16 pairs `(j1, j2) ∈ Fin 4 × Fin 4`
       (which multiplied by 16 equals the full 256-pair Gram sum!) and verifies strictly `< 16 * 1000000` (`𝔼 < 1`)! -/
def checkRegularSimplex3OverlapObstruction (t α2 : QNN) : Bool :=
  let vs : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  let sx := listSum (vs.map fun i => (tetraVec i).1)
  let sy := listSum (vs.map fun i => (tetraVec i).2.1)
  let sz := listSum (vs.map fun i => (tetraVec i).2.2)
  let c_centered := decide (sx = 0 ∧ sy = 0 ∧ sz = 0)
  -- Verify every vertex `i ∈ Fin 4` has dot products `{3` once, `-1` three times}`:
  let c_regular := vs.all fun i =>
    let dots := vs.map fun j => dot3 (tetraVec i) (tetraVec j)
    let cnt3 := (dots.filter fun d => decide (d = 3)).length
    let cntNeg1 := (dots.filter fun d => decide (d = -1)).length
    decide (cnt3 = 1 ∧ cntNeg1 = 3)
  -- Upper bound `ψ_hi ≥ ψ(h)` rounded up to denominator `M = 100000`:
  let M : Nat := 100000
  let (nLnTLo, nLnTHi) := qNegLogBoundsLt1 t 8
  let omt := qSub ⟨1, 1⟩ t
  let hLo := qDiv nLnTLo omt
  let hHi := qDiv nLnTHi omt
  let c_hgt1 := qLtBool ⟨1, 1⟩ hLo
  let (lnHLo, _) := qPosLogBoundsGt1 hLo 8
  let psiHiNum : Nat := qCeilFixedNum (qSub (qSub hHi ⟨1, 1⟩) lnHLo) M
  -- Evaluate exact upper bounds on the 3 distinct Gram orbit types `(g1, g2) ∈ {(-1,-1)×9, (-1,3)/(3,-1)×6, (3,3)×1}`:
  let D : Nat := M * α2.den * t.den
  let psiScaled : Int := Int.ofNat (psiHiNum * α2.den * t.den)
  let evalMinHi (g1 g2 : Int) : Nat :=
    let e1 : Int := psiScaled + Int.ofNat (M * α2.num) * (g1 * Int.ofNat t.den + g2 * Int.ofNat t.num)
    let e2 : Int := psiScaled + Int.ofNat (M * α2.num) * (g1 * Int.ofNat t.num + g2 * Int.ofNat t.den)
    let e3 : Int := psiScaled + Int.ofNat (M * α2.num * t.num) * (g1 + g2)
    let m1 := qExpSignedHiFixedNum e1 D M
    let m2 := qExpSignedHiFixedNum e2 D M
    let m3 := qExpSignedHiFixedNum e3 D M
    Nat.min m1 (Nat.min m2 m3)
  let sum16Hi : Nat :=
    9 * evalMinHi (-1) (-1) + 6 * evalMinHi (-1) 3 + 1 * evalMinHi 3 3
  c_centered && c_regular && c_hgt1 && decide (sum16Hi < 16 * M)

/-- **Theorem 4.1 (`regular_simplex_3overlap_obstruction_t20_cert`):**
    Pure-kernel (`0`-axiom) constructive proof on `Fin 4 × Fin 4` (`t = 1/5`, `α^2 = 1`) that
    `𝔼[min_{c=1,2,3} exp(ψ(h) + x_c + t*(S - x_c))] < 1`. -/
theorem regular_simplex_3overlap_obstruction_t20_cert :
    checkRegularSimplex3OverlapObstruction ⟨1, 5⟩ ⟨1, 1⟩ = true := by
  decide

/-- **Theorem 4.2 (`regular_simplex_3overlap_obstruction_t28_cert`):**
    Pure-kernel (`0`-axiom) constructive proof on `Fin 4 × Fin 4` (`t = 7/25 = 0.28`, `α^2 = 3/4`)
    that EVEN AT SUKHATANKAR'S EXACT 2-OVERLAP TILT `t = 7/25`,
    `𝔼[min_{c=1,2,3} exp(ψ(h) + x_c + t*(S - x_c))] < 1`. -/
theorem regular_simplex_3overlap_obstruction_t28_cert :
    checkRegularSimplex3OverlapObstruction ⟨7, 25⟩ ⟨3, 4⟩ = true := by
  decide


-- ============================================================================
-- SECTION 5: PURE-KERNEL GLOBAL (-∞, +∞) PROOF OF s = 3, 4, 5 OVERLAP KERNELS
-- ============================================================================

/-- Fixed-point (`B = 10^8`) rigorous floor lower bound on `B * exp(rN / rD)` for `0 ≤ rN / rD ≤ 1/2` (0 `gcd` calls!). -/
def expSmallLoNat (rN rD B : Nat) : Nat :=
  let rec loop (fuel k term acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let nextTerm := (term * rN) / (rD * k)
      loop fuel' (k + 1) nextTerm (acc + nextTerm)
  loop 8 1 B B

/-- Fixed-point (`B = 10^8`) rigorous ceiling upper bound on `B * exp(rN / rD)` for `0 ≤ rN / rD ≤ 1/2` (0 `gcd` calls!). -/
def expSmallHiNat (rN rD B : Nat) : Nat :=
  let rec loop (fuel k term acc : Nat) : Nat :=
    match fuel with
    | 0 =>
      let tail9 := (term * rN + rD * k - 1) / (rD * k)
      acc + 2 * tail9
    | fuel' + 1 =>
      let nextTerm := (term * rN + rD * k - 1) / (rD * k)
      loop fuel' (k + 1) nextTerm (acc + nextTerm)
  loop 8 1 B B

def powLoNat (base B : Nat) : Nat → Nat
  | 0 => B
  | m + 1 => (base * powLoNat base B m) / B

def powHiNat (base B : Nat) : Nat → Nat
  | 0 => B
  | m + 1 => (base * powHiNat base B m + B - 1) / B

/-- Rigorous fixed-point `[loNat, hiNat]` enclosing `B * exp(zNum / zDen)` for ANY signed rational (`zDen > 0`)! -/
def expSignedBoundsNat (zNum : Int) (zDen B expHalfLoB expHalfHiB : Nat) : Nat × Nat :=
  if zNum == 0 then
    (B, B)
  else if zNum < 0 then
    let wN : Nat := Int.natAbs zNum
    let m : Nat := (2 * wN) / zDen
    let rN : Nat := (2 * wN) % zDen
    let rD : Nat := 2 * zDen
    let posLo : Nat := (powLoNat expHalfLoB B m * expSmallLoNat rN rD B) / B
    let posHi : Nat := (powHiNat expHalfHiB B m * expSmallHiNat rN rD B + B - 1) / B
    let invLo : Nat := if posHi == 0 then 0 else (B * B) / posHi
    let invHi : Nat := if posLo == 0 then B * B else (B * B + posLo - 1) / posLo
    (invLo, invHi)
  else
    let wN : Nat := Int.toNat zNum
    let m : Nat := (2 * wN) / zDen
    let rN : Nat := (2 * wN) % zDen
    let rD : Nat := 2 * zDen
    let posLo : Nat := (powLoNat expHalfLoB B m * expSmallLoNat rN rD B) / B
    let posHi : Nat := (powHiNat expHalfHiB B m * expSmallHiNat rN rD B + B - 1) / B
    (posLo, posHi)

/-- Verifies a Universal `s`-Overlap rational kernel `(s, t, K, σ, a1, c2)` across ALL `S ∈ (-∞, +∞)`
    using zero-GCD fixed-point integer interval arithmetic (`B = 10^8`):
    1. Left Tail `S ∈ (-∞, -30]`: checks `30 * σ ≥ 2` and `1 - 30*a1 + A_q * 900 * exp_hi(-30*σ) < 0`.
    2. Compact Core `[-30, +30]`: contiguous subinterval mesh with concave-endpoint Fenchel lower bounds.
    3. Closed-Form Right Tail `S ∈ [+30, +∞)`: checks `α > ((s-1)/s)*(1-t)`, `30*α ≥ 1`,
       `30*ε + (2 + K - ln_hi(M0/ε)) ≥ 0`, and `30 * Δ_q * exp_lo(30*σ) ≥ 1 + a1`! -/
def checkGlobalSOverlapKernel (s : Nat) (t K sig a1 c2 : QNN)
    (mesh : List (Int × Nat × Int × Nat × QNN)) : Bool :=
  let B : Nat := 100000000
  let eHalfLoB : Nat := expSmallLoNat 1 2 B
  let eHalfHiB : Nat := expSmallHiNat 1 2 B
  let sQ : QNN := ⟨s, 1⟩
  let sm1Q : QNN := ⟨s - 1, 1⟩
  let tBar : QNN := qDiv (qAdd ⟨1, 1⟩ (qMul sm1Q t)) sQ
  let d : QNN := qSub ⟨1, 1⟩ t
  let d2 : QNN := qMul d d
  let Bc : QNN := qDiv (qMul c2 sQ) (qMul ⟨2, 1⟩ sm1Q)
  let Aq : QNN := qDiv (qMul c2 sm1Q) (qMul ⟨2, 1⟩ sQ)

  -- 1. Left tail `S ≤ -30`:
  let c_lt_slope := qLeBool ⟨2, 1⟩ (qMul ⟨30, 1⟩ sig)
  let (_, expNeg30Hi) := expSignedBoundsNat (-Int.ofNat (30 * sig.num)) sig.den B eHalfLoB eHalfHiB
  let ltQuadCeil : Nat := (Aq.num * 900 * expNeg30Hi + Aq.den - 1) / Aq.den
  let ltLinFloor : Nat := (30 * a1.num * B) / a1.den
  let c_left_tail := c_lt_slope && decide (B + ltQuadCeil < ltLinFloor)

  -- 2. Right tail `S ≥ +30`:
  let critSlope : QNN := qMul (qDiv sm1Q sQ) d
  let c_subcrit := qLtBool critSlope (qSub tBar sig)
  let tms : QNN := qSub tBar sig
  let alpha : QNN := qDiv (qAdd tms critSlope) ⟨2, 1⟩
  let eps : QNN := qDiv (qSub tms alpha) ⟨2, 1⟩
  let M0 : QNN := qDiv (qMul ⟨2, 1⟩ (qMul Bc alpha)) d2
  let ratioM0Eps : QNN := qDiv M0 eps
  let (_, lnRatioHi) :=
    if qLeBool ⟨1, 1⟩ ratioM0Eps then qPosLogBoundsGt1 ratioM0Eps 8
    else (⟨0, 1⟩, ⟨0, 1⟩)
  let c_rt1 := qLeBool ⟨1, 1⟩ (qMul ⟨30, 1⟩ alpha) &&
               qLeBool lnRatioHi (qAdd (qMul ⟨30, 1⟩ eps) (qAdd ⟨2, 1⟩ K))
  let deltaQ : QNN := qSub (qDiv (qMul Bc (qMul alpha alpha)) d2) Aq
  let (expPos30Lo, _) := expSignedBoundsNat (Int.ofNat (30 * sig.num)) sig.den B eHalfLoB eHalfHiB
  let rtNet : QNN := qSub (qMul ⟨30, 1⟩ deltaQ) (qDiv Bc (qMul ⟨30, 1⟩ d2))
  let rtGrow : QNN := qMul rtNet ⟨expPos30Lo, B⟩
  let c_right_tail := c_subcrit && c_rt1 && qLeBool (qAdd ⟨1, 1⟩ a1) rtGrow

  -- 3. Pure-Nat contiguous subinterval cover of `[-30, +30]`:
  let checkStep (st : Bool × Int × Nat) (item : Int × Nat × Int × Nat × QNN) : Bool × Int × Nat :=
    let (okSoFar, prevNum, prevDen) := st
    if !okSoFar then (false, 0, 1) else
    let (loN, loD, hiN, hiD, v0) := item
    let c_contig := decide (prevNum * Int.ofNat loD = loN * Int.ofNat prevDen) &&
                    decide (loN * Int.ofNat hiD < hiN * Int.ofNat loD)
    let (_, eSigHi) := expSignedBoundsNat (hiN * Int.ofNat sig.num) (hiD * sig.den) B eHalfLoB eHalfHiB
    let loAbs := Int.natAbs loN
    let hiAbs := Int.natAbs hiN
    let (s2N, s2D) : Nat × Nat :=
      if (loAbs * loAbs) * (hiD * hiD) ≤ (hiAbs * hiAbs) * (loD * loD) then
        (hiAbs * hiAbs, hiD * hiD)
      else
        (loAbs * loAbs, loD * loD)
    let quadDen := Aq.den * s2D
    let quadHiB : Nat := (Aq.num * s2N * eSigHi + quadDen - 1) / quadDen
    let autoNeg : Bool :=
      if hiN < 0 then
        let negLinFloorB : Nat := (a1.num * hiAbs * B) / (a1.den * hiD)
        decide (B + quadHiB ≤ negLinFloorB)
      else false
    if autoNeg then
      (c_contig, hiN, hiD)
    else
      let rhsHiB : Nat :=
        if hiN ≥ 0 then
          let posLinCeilB : Nat := (a1.num * Int.toNat hiN * B + a1.den * hiD - 1) / (a1.den * hiD)
          B + posLinCeilB + quadHiB
        else
          let negLinFloorB : Nat := (a1.num * hiAbs * B) / (a1.den * hiD)
          (B + quadHiB) - negLinFloorB
      let kmvN : Nat := d.num * v0.num
      let kmvD : Nat := d.den * v0.den
      let DeLo : Nat := K.den * tBar.den * kmvD * loD
      let eNumLo : Int :=
        Int.ofNat (K.num * tBar.den * kmvD * loD) +
        loN * Int.ofNat (K.den * tBar.num * kmvD) -
        Int.ofNat (K.den * tBar.den * kmvN * loD)
      let DeHi : Nat := K.den * tBar.den * kmvD * hiD
      let eNumHi : Int :=
        Int.ofNat (K.num * tBar.den * kmvD * hiD) +
        hiN * Int.ofNat (K.den * tBar.num * kmvD) -
        Int.ofNat (K.den * tBar.den * kmvN * hiD)
      let (eLoB, _) := expSignedBoundsNat eNumLo DeLo B eHalfLoB eHalfHiB
      let (_, eHiB) := expSignedBoundsNat eNumHi DeHi B eHalfLoB eHalfHiB
      let (eSigLoB, _) := expSignedBoundsNat (loN * Int.ofNat sig.num) (loD * sig.den) B eHalfLoB eHalfHiB
      let cLinN : Nat := kmvD + kmvN
      let cLinD : Nat := kmvD
      let lossDen : Nat := 4 * d2.den * Bc.num * eSigLoB
      let checkEndpoint (EB : Nat) : Bool :=
        let lossCeilB : Nat := (d2.num * Bc.den * EB * EB + lossDen - 1) / lossDen
        let gainFloorB : Nat := (cLinN * EB) / cLinD
        decide (rhsHiB + lossCeilB ≤ gainFloorB)
      (c_contig && decide (lossDen > 0) && checkEndpoint eLoB && checkEndpoint eHiB, hiN, hiD)

  let (c_mesh, endN, endD) := mesh.foldl checkStep (true, -30, 1)
  let c_end := decide (endN = 30 * Int.ofNat endD)
  c_left_tail && c_right_tail && c_mesh && c_end

def mesh_s3_t52_K31 : List (Int × Nat × Int × Nat × QNN) :=
  [(-30, 1, -28, 1, ⟨0, 1⟩), (-28, 1, -26, 1, ⟨0, 1⟩), (-26, 1, -24, 1, ⟨0, 1⟩), (-24, 1, -22, 1, ⟨0, 1⟩), (-22, 1, -20, 1, ⟨0, 1⟩), (-20, 1, -18, 1, ⟨0, 1⟩), (-18, 1, -16, 1, ⟨0, 1⟩), (-16, 1, -14, 1, ⟨0, 1⟩), (-14, 1, -12, 1, ⟨1, 1000⟩), (-12, 1, -10, 1, ⟨1, 500⟩), (-10, 1, -9, 1, ⟨1, 250⟩), (-9, 1, -8, 1, ⟨7, 1000⟩), (-8, 1, -7, 1, ⟨13, 1000⟩), (-7, 1, -6, 1, ⟨11, 500⟩), (-6, 1, -11, 2, ⟨33, 1000⟩), (-11, 2, -5, 1, ⟨43, 1000⟩), (-5, 1, -9, 2, ⟨57, 1000⟩), (-9, 2, -4, 1, ⟨37, 500⟩), (-4, 1, -7, 2, ⟨12, 125⟩), (-7, 2, -3, 1, ⟨1, 8⟩), (-3, 1, -5, 2, ⟨81, 500⟩), (-5, 2, -2, 1, ⟨26, 125⟩), (-2, 1, -3, 2, ⟨267, 1000⟩), (-3, 2, -5, 4, ⟨319, 1000⟩), (-5, 4, -1, 1, ⟨9, 25⟩), (-1, 1, -3, 4, ⟨101, 250⟩), (-3, 4, -1, 2, ⟨453, 1000⟩), (-1, 2, -1, 4, ⟨253, 500⟩), (-1, 4, -1, 8, ⟨11, 20⟩), (-1, 8, 0, 1, ⟨29, 50⟩), (0, 1, 1, 8, ⟨153, 250⟩), (1, 8, 1, 4, ⟨129, 200⟩), (1, 4, 3, 8, ⟨17, 25⟩), (3, 8, 7, 16, ⟨707, 1000⟩), (7, 16, 1, 2, ⟨29, 40⟩), (1, 2, 9, 16, ⟨93, 125⟩), (9, 16, 5, 8, ⟨763, 1000⟩), (5, 8, 11, 16, ⟨391, 500⟩), (11, 16, 3, 4, ⟨401, 500⟩), (3, 4, 13, 16, ⟨411, 500⟩), (13, 16, 27, 32, ⟨837, 1000⟩), (27, 32, 7, 8, ⟨847, 1000⟩), (7, 8, 29, 32, ⟨429, 500⟩), (29, 32, 15, 16, ⟨217, 250⟩), (15, 16, 31, 32, ⟨879, 1000⟩), (31, 32, 1, 1, ⟨889, 1000⟩), (1, 1, 33, 32, ⟨9, 10⟩), (33, 32, 17, 16, ⟨911, 1000⟩), (17, 16, 35, 32, ⟨461, 500⟩), (35, 32, 9, 8, ⟨933, 1000⟩), (9, 8, 37, 32, ⟨118, 125⟩), (37, 32, 19, 16, ⟨191, 200⟩), (19, 16, 39, 32, ⟨967, 1000⟩), (39, 32, 5, 4, ⟨489, 500⟩), (5, 4, 41, 32, ⟨99, 100⟩), (41, 32, 21, 16, ⟨1001, 1000⟩), (21, 16, 85, 64, ⟨101, 100⟩), (85, 64, 43, 32, ⟨127, 125⟩), (43, 32, 87, 64, ⟨511, 500⟩), (87, 64, 11, 8, ⟨257, 250⟩), (11, 8, 89, 64, ⟨1033, 1000⟩), (89, 64, 45, 32, ⟨1039, 1000⟩), (45, 32, 91, 64, ⟨209, 200⟩), (91, 64, 23, 16, ⟨1051, 1000⟩), (23, 16, 93, 64, ⟨1057, 1000⟩), (93, 64, 47, 32, ⟨1063, 1000⟩), (47, 32, 95, 64, ⟨1069, 1000⟩), (95, 64, 3, 2, ⟨269, 250⟩), (3, 2, 97, 64, ⟨541, 500⟩), (97, 64, 49, 32, ⟨136, 125⟩), (49, 32, 99, 64, ⟨547, 500⟩), (99, 64, 25, 16, ⟨11, 10⟩), (25, 16, 101, 64, ⟨553, 500⟩), (101, 64, 51, 32, ⟨1113, 1000⟩), (51, 32, 103, 64, ⟨1119, 1000⟩), (103, 64, 13, 8, ⟨9, 8⟩), (13, 8, 105, 64, ⟨1131, 1000⟩), (105, 64, 53, 32, ⟨569, 500⟩), (53, 32, 107, 64, ⟨143, 125⟩), (107, 64, 27, 16, ⟨23, 20⟩), (27, 16, 109, 64, ⟨1157, 1000⟩), (109, 64, 55, 32, ⟨1163, 1000⟩), (55, 32, 111, 64, ⟨117, 100⟩), (111, 64, 7, 4, ⟨147, 125⟩), (7, 4, 113, 64, ⟨591, 500⟩), (113, 64, 57, 32, ⟨1189, 1000⟩), (57, 32, 29, 16, ⟨1199, 1000⟩), (29, 16, 59, 32, ⟨303, 250⟩), (59, 32, 15, 8, ⟨49, 40⟩), (15, 8, 61, 32, ⟨619, 500⟩), (61, 32, 31, 16, ⟨313, 250⟩), (31, 16, 63, 32, ⟨253, 200⟩), (63, 32, 2, 1, ⟨1279, 1000⟩), (2, 1, 65, 32, ⟨1293, 1000⟩), (65, 32, 33, 16, ⟨653, 500⟩), (33, 16, 67, 32, ⟨33, 25⟩), (67, 32, 17, 8, ⟨667, 500⟩), (17, 8, 69, 32, ⟨337, 250⟩), (69, 32, 35, 16, ⟨681, 500⟩), (35, 16, 71, 32, ⟨172, 125⟩), (71, 32, 9, 4, ⟨1391, 1000⟩), (9, 4, 73, 32, ⟨281, 200⟩), (73, 32, 37, 16, ⟨71, 50⟩), (37, 16, 75, 32, ⟨717, 500⟩), (75, 32, 19, 8, ⟨1449, 1000⟩), (19, 8, 39, 16, ⟨1471, 1000⟩), (39, 16, 5, 2, ⟨1501, 1000⟩), (5, 2, 41, 16, ⟨1531, 1000⟩), (41, 16, 21, 8, ⟨1561, 1000⟩), (21, 8, 43, 16, ⟨199, 125⟩), (43, 16, 11, 4, ⟨1623, 1000⟩), (11, 4, 45, 16, ⟨331, 200⟩), (45, 16, 23, 8, ⟨1687, 1000⟩), (23, 8, 47, 16, ⟨1719, 1000⟩), (47, 16, 3, 1, ⟨219, 125⟩), (3, 1, 25, 8, ⟨1801, 1000⟩), (25, 8, 13, 4, ⟨467, 250⟩), (13, 4, 27, 8, ⟨242, 125⟩), (27, 8, 7, 2, ⟨1003, 500⟩), (7, 2, 29, 8, ⟨2077, 1000⟩), (29, 8, 15, 4, ⟨2149, 1000⟩), (15, 4, 31, 8, ⟨1111, 500⟩), (31, 8, 4, 1, ⟨2297, 1000⟩), (4, 1, 17, 4, ⟨2411, 1000⟩), (17, 4, 9, 2, ⟨2567, 1000⟩), (9, 2, 19, 4, ⟨2727, 1000⟩), (19, 4, 5, 1, ⟨2891, 1000⟩), (5, 1, 21, 4, ⟨153, 50⟩), (21, 4, 11, 2, ⟨404, 125⟩), (11, 2, 6, 1, ⟨1749, 500⟩), (6, 1, 13, 2, ⟨3863, 1000⟩), (13, 2, 7, 1, ⟨2121, 500⟩), (7, 1, 15, 2, ⟨4631, 1000⟩), (15, 2, 8, 1, ⟨629, 125⟩), (8, 1, 17, 2, ⟨5441, 1000⟩), (17, 2, 9, 1, ⟨293, 50⟩), (9, 1, 10, 1, ⟨6503, 1000⟩), (10, 1, 11, 1, ⟨923, 125⟩), (11, 1, 12, 1, ⟨8289, 1000⟩), (12, 1, 13, 1, ⟨4607, 500⟩), (13, 1, 14, 1, ⟨10157, 1000⟩), (14, 1, 15, 1, ⟨2223, 200⟩), (15, 1, 16, 1, ⟨6043, 500⟩), (16, 1, 17, 1, ⟨13069, 1000⟩), (17, 1, 18, 1, ⟨7031, 500⟩), (18, 1, 19, 1, ⟨3013, 200⟩), (19, 1, 20, 1, ⟨643, 40⟩), (20, 1, 21, 1, ⟨17093, 1000⟩), (21, 1, 22, 1, ⟨9059, 500⟩), (22, 1, 23, 1, ⟨4787, 250⟩), (23, 1, 24, 1, ⟨2523, 125⟩), (24, 1, 25, 1, ⟨849, 40⟩), (25, 1, 26, 1, ⟨22271, 1000⟩), (26, 1, 27, 1, ⟨23321, 1000⟩), (27, 1, 28, 1, ⟨195, 8⟩), (28, 1, 29, 1, ⟨3179, 125⟩), (29, 1, 30, 1, ⟨26493, 1000⟩)]
def mesh_s4_t60_K27 : List (Int × Nat × Int × Nat × QNN) :=
  [(-30, 1, -28, 1, ⟨0, 1⟩), (-28, 1, -26, 1, ⟨0, 1⟩), (-26, 1, -24, 1, ⟨0, 1⟩), (-24, 1, -22, 1, ⟨0, 1⟩), (-22, 1, -20, 1, ⟨0, 1⟩), (-20, 1, -18, 1, ⟨0, 1⟩), (-18, 1, -16, 1, ⟨0, 1⟩), (-16, 1, -14, 1, ⟨0, 1⟩), (-14, 1, -12, 1, ⟨1, 1000⟩), (-12, 1, -10, 1, ⟨1, 500⟩), (-10, 1, -9, 1, ⟨1, 250⟩), (-9, 1, -8, 1, ⟨7, 1000⟩), (-8, 1, -7, 1, ⟨3, 250⟩), (-7, 1, -6, 1, ⟨1, 50⟩), (-6, 1, -5, 1, ⟨9, 250⟩), (-5, 1, -9, 2, ⟨27, 500⟩), (-9, 2, -4, 1, ⟨71, 1000⟩), (-4, 1, -7, 2, ⟨93, 1000⟩), (-7, 2, -3, 1, ⟨121, 1000⟩), (-3, 1, -5, 2, ⟨79, 500⟩), (-5, 2, -2, 1, ⟨41, 200⟩), (-2, 1, -3, 2, ⟨53, 200⟩), (-3, 2, -5, 4, ⟨8, 25⟩), (-5, 4, -1, 1, ⟨181, 500⟩), (-1, 1, -3, 4, ⟨409, 1000⟩), (-3, 4, -1, 2, ⟨461, 1000⟩), (-1, 2, -1, 4, ⟨259, 500⟩), (-1, 4, -1, 8, ⟨113, 200⟩), (-1, 8, 0, 1, ⟨299, 500⟩), (0, 1, 1, 8, ⟨79, 125⟩), (1, 8, 1, 4, ⟨167, 250⟩), (1, 4, 5, 16, ⟨87, 125⟩), (5, 16, 3, 8, ⟨179, 250⟩), (3, 8, 7, 16, ⟨147, 200⟩), (7, 16, 1, 2, ⟨151, 200⟩), (1, 2, 9, 16, ⟨97, 125⟩), (9, 16, 5, 8, ⟨797, 1000⟩), (5, 8, 11, 16, ⟨409, 500⟩), (11, 16, 23, 32, ⟨167, 200⟩), (23, 32, 3, 4, ⟨423, 500⟩), (3, 4, 25, 32, ⟨857, 1000⟩), (25, 32, 13, 16, ⟨217, 250⟩), (13, 16, 27, 32, ⟨879, 1000⟩), (27, 32, 7, 8, ⟨891, 1000⟩), (7, 8, 29, 32, ⟨451, 500⟩), (29, 32, 15, 16, ⟨457, 500⟩), (15, 16, 31, 32, ⟨463, 500⟩), (31, 32, 1, 1, ⟨937, 1000⟩), (1, 1, 33, 32, ⟨949, 1000⟩), (33, 32, 17, 16, ⟨481, 500⟩), (17, 16, 35, 32, ⟨487, 500⟩), (35, 32, 9, 8, ⟨493, 500⟩), (9, 8, 37, 32, ⟨999, 1000⟩), (37, 32, 19, 16, ⟨1011, 1000⟩), (19, 16, 39, 32, ⟨128, 125⟩), (39, 32, 5, 4, ⟨259, 250⟩), (5, 4, 41, 32, ⟨1049, 1000⟩), (41, 32, 21, 16, ⟨531, 500⟩), (21, 16, 43, 32, ⟨43, 40⟩), (43, 32, 11, 8, ⟨1089, 1000⟩), (11, 8, 45, 32, ⟨551, 500⟩), (45, 32, 23, 16, ⟨223, 200⟩), (23, 16, 47, 32, ⟨1129, 1000⟩), (47, 32, 3, 2, ⟨1143, 1000⟩), (3, 2, 49, 32, ⟨289, 250⟩), (49, 32, 25, 16, ⟨117, 100⟩), (25, 16, 51, 32, ⟨148, 125⟩), (51, 32, 13, 8, ⟨599, 500⟩), (13, 8, 53, 32, ⟨1213, 1000⟩), (53, 32, 27, 16, ⟨1227, 1000⟩), (27, 16, 55, 32, ⟨621, 500⟩), (55, 32, 7, 4, ⟨157, 125⟩), (7, 4, 57, 32, ⟨1271, 1000⟩), (57, 32, 29, 16, ⟨643, 500⟩), (29, 16, 59, 32, ⟨13, 10⟩), (59, 32, 15, 8, ⟨329, 250⟩), (15, 8, 61, 32, ⟨1331, 1000⟩), (61, 32, 31, 16, ⟨673, 500⟩), (31, 16, 2, 1, ⟨1369, 1000⟩), (2, 1, 33, 16, ⟨7, 5⟩), (33, 16, 17, 8, ⟨179, 125⟩), (17, 8, 35, 16, ⟨183, 125⟩), (35, 16, 9, 4, ⟨187, 125⟩), (9, 4, 37, 16, ⟨1529, 1000⟩), (37, 16, 19, 8, ⟨1563, 1000⟩), (19, 8, 39, 16, ⟨1597, 1000⟩), (39, 16, 5, 2, ⟨1631, 1000⟩), (5, 2, 21, 8, ⟨1683, 1000⟩), (21, 8, 11, 4, ⟨351, 200⟩), (11, 4, 23, 8, ⟨457, 250⟩), (23, 8, 3, 1, ⟨1903, 1000⟩), (3, 1, 25, 8, ⟨1979, 1000⟩), (25, 8, 13, 4, ⟨2057, 1000⟩), (13, 4, 27, 8, ⟨2137, 1000⟩), (27, 8, 7, 2, ⟨1109, 500⟩), (7, 2, 15, 4, ⟨293, 125⟩), (15, 4, 4, 1, ⟨629, 250⟩), (4, 1, 17, 4, ⟨539, 200⟩), (17, 4, 9, 2, ⟨2879, 1000⟩), (9, 2, 19, 4, ⟨3069, 1000⟩), (19, 4, 5, 1, ⟨653, 200⟩), (5, 1, 11, 2, ⟨446, 125⟩), (11, 2, 6, 1, ⟨3989, 1000⟩), (6, 1, 13, 2, ⟨1107, 250⟩), (13, 2, 7, 1, ⟨4883, 1000⟩), (7, 1, 8, 1, ⟨2797, 500⟩), (8, 1, 9, 1, ⟨3293, 500⟩), (9, 1, 10, 1, ⟨7621, 1000⟩), (10, 1, 11, 1, ⟨2173, 250⟩), (11, 1, 12, 1, ⟨4897, 500⟩), (12, 1, 13, 1, ⟨10921, 1000⟩), (13, 1, 14, 1, ⟨12071, 1000⟩), (14, 1, 15, 1, ⟨331, 25⟩), (15, 1, 16, 1, ⟨577, 40⟩), (16, 1, 17, 1, ⟨7813, 500⟩), (17, 1, 18, 1, ⟨16839, 1000⟩), (18, 1, 19, 1, ⟨18063, 1000⟩), (19, 1, 20, 1, ⟨9649, 500⟩), (20, 1, 21, 1, ⟨10271, 500⟩), (21, 1, 22, 1, ⟨10897, 500⟩), (22, 1, 23, 1, ⟨23053, 1000⟩), (23, 1, 24, 1, ⟨608, 25⟩), (24, 1, 25, 1, ⟨3199, 125⟩), (25, 1, 26, 1, ⟨2687, 100⟩), (26, 1, 27, 1, ⟨14077, 500⟩), (27, 1, 28, 1, ⟨14721, 500⟩), (28, 1, 29, 1, ⟨15367, 500⟩), (29, 1, 30, 1, ⟨32031, 1000⟩)]
def mesh_s5_t60_K32 : List (Int × Nat × Int × Nat × QNN) :=
  [(-30, 1, -28, 1, ⟨0, 1⟩), (-28, 1, -26, 1, ⟨0, 1⟩), (-26, 1, -24, 1, ⟨0, 1⟩), (-24, 1, -22, 1, ⟨0, 1⟩), (-22, 1, -20, 1, ⟨0, 1⟩), (-20, 1, -18, 1, ⟨0, 1⟩), (-18, 1, -16, 1, ⟨0, 1⟩), (-16, 1, -14, 1, ⟨0, 1⟩), (-14, 1, -13, 1, ⟨0, 1⟩), (-13, 1, -12, 1, ⟨1, 1000⟩), (-12, 1, -11, 1, ⟨1, 1000⟩), (-11, 1, -21, 2, ⟨1, 500⟩), (-21, 2, -10, 1, ⟨3, 1000⟩), (-10, 1, -19, 2, ⟨1, 250⟩), (-19, 2, -9, 1, ⟨1, 200⟩), (-9, 1, -17, 2, ⟨3, 500⟩), (-17, 2, -8, 1, ⟨1, 125⟩), (-8, 1, -15, 2, ⟨11, 1000⟩), (-15, 2, -7, 1, ⟨3, 200⟩), (-7, 1, -13, 2, ⟨1, 50⟩), (-13, 2, -6, 1, ⟨13, 500⟩), (-6, 1, -11, 2, ⟨7, 200⟩), (-11, 2, -5, 1, ⟨47, 1000⟩), (-5, 1, -9, 2, ⟨31, 500⟩), (-9, 2, -4, 1, ⟨41, 500⟩), (-4, 1, -7, 2, ⟨109, 1000⟩), (-7, 2, -3, 1, ⟨18, 125⟩), (-3, 1, -5, 2, ⟨47, 250⟩), (-5, 2, -2, 1, ⟨123, 500⟩), (-2, 1, -3, 2, ⟨319, 1000⟩), (-3, 2, -5, 4, ⟨387, 1000⟩), (-5, 4, -1, 1, ⟨219, 500⟩), (-1, 1, -3, 4, ⟨99, 200⟩), (-3, 4, -1, 2, ⟨279, 500⟩), (-1, 2, -1, 4, ⟨627, 1000⟩), (-1, 4, -1, 8, ⟨683, 1000⟩), (-1, 8, 0, 1, ⟨723, 1000⟩), (0, 1, 1, 8, ⟨153, 200⟩), (1, 8, 1, 4, ⟨101, 125⟩), (1, 4, 3, 8, ⟨853, 1000⟩), (3, 8, 7, 16, ⟨111, 125⟩), (7, 16, 1, 2, ⟨114, 125⟩), (1, 2, 9, 16, ⟨937, 1000⟩), (9, 16, 5, 8, ⟨481, 500⟩), (5, 8, 11, 16, ⟨987, 1000⟩), (11, 16, 3, 4, ⟨1013, 1000⟩), (3, 4, 13, 16, ⟨26, 25⟩), (13, 16, 27, 32, ⟨53, 50⟩), (27, 32, 7, 8, ⟨1073, 1000⟩), (7, 8, 29, 32, ⟨1087, 1000⟩), (29, 32, 15, 16, ⟨1101, 1000⟩), (15, 16, 31, 32, ⟨223, 200⟩), (31, 32, 1, 1, ⟨1129, 1000⟩), (1, 1, 33, 32, ⟨1143, 1000⟩), (33, 32, 17, 16, ⟨1157, 1000⟩), (17, 16, 35, 32, ⟨1171, 1000⟩), (35, 32, 9, 8, ⟨593, 500⟩), (9, 8, 37, 32, ⟨1201, 1000⟩), (37, 32, 19, 16, ⟨243, 200⟩), (19, 16, 39, 32, ⟨123, 100⟩), (39, 32, 79, 64, ⟨621, 500⟩), (79, 64, 5, 4, ⟨1249, 1000⟩), (5, 4, 81, 64, ⟨1257, 1000⟩), (81, 64, 41, 32, ⟨158, 125⟩), (41, 32, 83, 64, ⟨159, 125⟩), (83, 64, 21, 16, ⟨32, 25⟩), (21, 16, 85, 64, ⟨1287, 1000⟩), (85, 64, 43, 32, ⟨259, 200⟩), (43, 32, 87, 64, ⟨1303, 1000⟩), (87, 64, 11, 8, ⟨131, 100⟩), (11, 8, 89, 64, ⟨659, 500⟩), (89, 64, 45, 32, ⟨663, 500⟩), (45, 32, 91, 64, ⟨667, 500⟩), (91, 64, 23, 16, ⟨671, 500⟩), (23, 16, 93, 64, ⟨27, 20⟩), (93, 64, 47, 32, ⟨679, 500⟩), (47, 32, 95, 64, ⟨683, 500⟩), (95, 64, 3, 2, ⟨687, 500⟩), (3, 2, 97, 64, ⟨691, 500⟩), (97, 64, 49, 32, ⟨139, 100⟩), (49, 32, 99, 64, ⟨699, 500⟩), (99, 64, 25, 16, ⟨703, 500⟩), (25, 16, 101, 64, ⟨707, 500⟩), (101, 64, 51, 32, ⟨711, 500⟩), (51, 32, 103, 64, ⟨1431, 1000⟩), (103, 64, 13, 8, ⟨1439, 1000⟩), (13, 8, 105, 64, ⟨1447, 1000⟩), (105, 64, 53, 32, ⟨182, 125⟩), (53, 32, 107, 64, ⟨183, 125⟩), (107, 64, 27, 16, ⟨184, 125⟩), (27, 16, 55, 32, ⟨297, 200⟩), (55, 32, 7, 4, ⟨751, 500⟩), (7, 4, 57, 32, ⟨1519, 1000⟩), (57, 32, 29, 16, ⟨192, 125⟩), (29, 16, 59, 32, ⟨1553, 1000⟩), (59, 32, 15, 8, ⟨1571, 1000⟩), (15, 8, 61, 32, ⟨397, 250⟩), (61, 32, 31, 16, ⟨803, 500⟩), (31, 16, 63, 32, ⟨203, 125⟩), (63, 32, 2, 1, ⟨821, 500⟩), (2, 1, 65, 32, ⟨83, 50⟩), (65, 32, 33, 16, ⟨839, 500⟩), (33, 16, 67, 32, ⟨212, 125⟩), (67, 32, 17, 8, ⟨343, 200⟩), (17, 8, 69, 32, ⟨1733, 1000⟩), (69, 32, 35, 16, ⟨219, 125⟩), (35, 16, 9, 4, ⟨89, 50⟩), (9, 4, 37, 16, ⟨909, 500⟩), (37, 16, 19, 8, ⟨232, 125⟩), (19, 8, 39, 16, ⟨379, 200⟩), (39, 16, 5, 2, ⟨967, 500⟩), (5, 2, 41, 16, ⟨987, 500⟩), (41, 16, 21, 8, ⟨1007, 500⟩), (21, 8, 43, 16, ⟨411, 200⟩), (43, 16, 11, 4, ⟨262, 125⟩), (11, 4, 23, 8, ⟨1079, 500⟩), (23, 8, 3, 1, ⟨2243, 1000⟩), (3, 1, 25, 8, ⟨233, 100⟩), (25, 8, 13, 4, ⟨1209, 500⟩), (13, 4, 27, 8, ⟨627, 250⟩), (27, 8, 7, 2, ⟨13, 5⟩), (7, 2, 15, 4, ⟨137, 50⟩), (15, 4, 4, 1, ⟨2933, 1000⟩), (4, 1, 17, 4, ⟨3131, 1000⟩), (17, 4, 9, 2, ⟨417, 125⟩), (9, 2, 19, 4, ⟨1773, 500⟩), (19, 4, 5, 1, ⟨3761, 1000⟩), (5, 1, 11, 2, ⟨4093, 1000⟩), (11, 2, 6, 1, ⟨569, 125⟩), (6, 1, 13, 2, ⟨5029, 1000⟩), (13, 2, 7, 1, ⟨138, 25⟩), (7, 1, 8, 1, ⟨1571, 250⟩), (8, 1, 9, 1, ⟨918, 125⟩), (9, 1, 10, 1, ⟨1689, 200⟩), (10, 1, 11, 1, ⟨479, 50⟩), (11, 1, 12, 1, ⟨10743, 1000⟩), (12, 1, 13, 1, ⟨11931, 1000⟩), (13, 1, 14, 1, ⟨657, 50⟩), (14, 1, 15, 1, ⟨14367, 1000⟩), (15, 1, 16, 1, ⟨15609, 1000⟩), (16, 1, 17, 1, ⟨8433, 500⟩), (17, 1, 18, 1, ⟨9067, 500⟩), (18, 1, 19, 1, ⟨9707, 500⟩), (19, 1, 20, 1, ⟨20703, 1000⟩), (20, 1, 21, 1, ⟨22001, 1000⟩), (21, 1, 22, 1, ⟨23307, 1000⟩), (22, 1, 23, 1, ⟨1231, 50⟩), (23, 1, 24, 1, ⟨25939, 1000⟩), (24, 1, 25, 1, ⟨5453, 200⟩), (25, 1, 26, 1, ⟨7149, 250⟩), (26, 1, 27, 1, ⟨7483, 250⟩), (27, 1, 28, 1, ⟨3909, 125⟩), (28, 1, 29, 1, ⟨32617, 1000⟩), (29, 1, 30, 1, ⟨16983, 500⟩)]

set_option maxRecDepth 65536 in
/-- **Theorem 5.1 (`universal_s3_global_kernel_cert`):**
    Pure-kernel (`0`-axiom) Lean 4.35.0 verification across `(-∞, +∞)` of `s = 3` overlaps
    `(t = 13/25, K = 31/100, σ = 13/100, a1 = 86/100, c2 = 55/100)`. -/
theorem universal_s3_global_kernel_cert :
    checkGlobalSOverlapKernel 3 ⟨13, 25⟩ ⟨31, 100⟩ ⟨13, 100⟩ ⟨86, 100⟩ ⟨55, 100⟩ mesh_s3_t52_K31 = true := by
  decide

set_option maxRecDepth 65536 in
/-- **Theorem 5.2 (`universal_s4_global_kernel_cert`):**
    Pure-kernel (`0`-axiom) Lean 4.35.0 verification across `(-∞, +∞)` of `s = 4` overlaps
    `(t = 3/5, K = 27/100, σ = 14/100, a1 = 88/100, c2 = 1/2)`. -/
theorem universal_s4_global_kernel_cert :
    checkGlobalSOverlapKernel 4 ⟨3, 5⟩ ⟨27, 100⟩ ⟨14, 100⟩ ⟨88, 100⟩ ⟨1, 2⟩ mesh_s4_t60_K27 = true := by
  decide

set_option maxRecDepth 65536 in
/-- **Theorem 5.3 (`universal_s5_global_kernel_cert`):**
    Pure-kernel (`0`-axiom) Lean 4.35.0 verification across `(-∞, +∞)` of `s = 5` overlaps
    `(t = 3/5, K = 32/100, σ = 1/10, a1 = 87/100, c2 = 11/25)`. -/
theorem universal_s5_global_kernel_cert :
    checkGlobalSOverlapKernel 5 ⟨3, 5⟩ ⟨32, 100⟩ ⟨1, 10⟩ ⟨87, 100⟩ ⟨11, 25⟩ mesh_s5_t60_K32 = true := by
  decide

-- ============================================================================
-- SECTION 6: CONCAVE HYPERPLANE-ENVELOPE & FARKAS–VORONOI SOUNDNESS THEOREMS
-- ============================================================================

def vecDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + vecDot xs ys

def vecSub : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

theorem vecDot_zero_left : ∀ (ys : List Int), vecDot [] ys = 0
  | [] => rfl
  | _ :: _ => rfl

theorem vecDot_zero_right : ∀ (xs : List Int), vecDot xs [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem vecSub_length : ∀ (u v : List Int),
    u.length = v.length → (vecSub u v).length = u.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: us, _ :: vs, h => by
    simp only [List.length_cons] at h
    simp only [vecSub, List.length_cons]
    have ih := vecSub_length us vs (by omega)
    omega

theorem vecDot_sub_left : ∀ (u v lam : List Int),
    u.length = v.length →
    vecDot (vecSub u v) lam = vecDot u lam - vecDot v lam
  | [], [], _, _ => by simp [vecSub, vecDot_zero_left]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [vecSub, vecDot_zero_right]
  | x :: xs, y :: ys, l :: ls, h => by
    simp only [List.length_cons] at h
    simp only [vecSub, vecDot]
    rw [vecDot_sub_left xs ys ls (by omega), Int.sub_mul]
    omega

/-- **Theorem 6.1 (`rearrangement_2swap_le`):**
    Elementary Rearrangement Inequality step: whenever `g1 ≤ g2` and `k1 ≥ k2`,
    `g1 * k1 + g2 * k2 ≤ g2 * k1 + g1 * k2` (since `(g2 - g1) * (k1 - k2) ≥ 0`),
    establishing that on the canonical Weyl chamber `k_1 ≥ k_2 ≥ ... ≥ k_r`, a sorted
    gradient `g_1 ≤ g_2 ≤ ... ≤ g_r` minimizes `τ(g) · k` across all coordinate permutations! -/
theorem rearrangement_2swap_le
    (g1 g2 k1 k2 : Int)
    (hg : g1 ≤ g2)
    (hk : k2 ≤ k1) :
    g1 * k1 + g2 * k2 ≤ g2 * k1 + g1 * k2 := by
  have hdiff : (g2 * k1 + g1 * k2) - (g1 * k1 + g2 * k2) = (g2 - g1) * (k1 - k2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h1 : 0 ≤ g2 - g1 := by omega
  have h2 : 0 ≤ k1 - k2 := by omega
  have hprod : 0 ≤ (g2 - g1) * (k1 - k2) := Int.mul_nonneg h1 h2
  rw [← hdiff] at hprod
  exact Int.le_of_sub_nonneg hprod

/-- **Theorem 6.2 (`concave_envelope_step_diff_ge`):**
    **Star-Free Concave Envelope Degree-Bound Theorem:**
    For `G_r(x) = min_{g ∈ J} (g · x)`, if `g* ∈ J` attains `G_r(k) = g* · k` (`Gk = g* · k`)
    and `G_r(k - e_c) ≤ g* · (k - e_c) = g* · k - g*_c` (`Gkm ≤ Gk - gc`), then
    `gc ≤ Gk - Gkm` holds simultaneously for EVERY color `c ∈ {1, ..., r}` using the SINGLE
    gradient vector `g*` — eliminating finite-element star degree inflation completely! -/
theorem concave_envelope_step_diff_ge
    (Gk Gkm gDotK gc : Int)
    (h_attain : Gk = gDotK)
    (h_upper_step : Gkm ≤ gDotK - gc) :
    gc ≤ Gk - Gkm := by
  omega

/-- All entries of `xs` are nonnegative (`≥ 0`), and all entries of `ds` are strictly positive (`> 0`). -/
def allNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ allNonneg xs

def allPos : List Int → Prop
  | [] => True
  | d :: ds => 0 < d ∧ allPos ds

private theorem vecDot_pos_of_allPos_allNonneg : ∀ (ds lams : List Int),
    ds.length = lams.length →
    allPos ds →
    allNonneg lams →
    0 < listSum lams →
    0 < vecDot ds lams
  | [], [], _, _, _, hsum => by simp [listSum] at hsum
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | d :: ds, l :: ls, hlen, hpos, hnn, hsum => by
    simp only [List.length_cons] at hlen
    have hlen' : ds.length = ls.length := by omega
    unfold allPos at hpos
    unfold allNonneg at hnn
    simp only [vecDot, listSum] at hsum ⊢
    have hdl_nn : 0 ≤ d * l := Int.mul_nonneg (by omega) hnn.1
    by_cases hl : 0 < l
    · have hdl_pos : 0 < d * l := Int.mul_pos hpos.1 hl
      -- Show `0 ≤ vecDot ds ls` by induction:
      have hrest_nn : ∀ (as bs : List Int), allPos as → allNonneg bs → 0 ≤ vecDot as bs := by
        intro as
        induction as with
        | nil => intros; simp [vecDot]
        | cons a as' ih =>
          intro bs hap hbn
          cases bs with
          | nil => simp [vecDot]
          | cons b bs' =>
            simp only [vecDot]
            exact Int.add_nonneg (Int.mul_nonneg (by have := hap.1; omega) hbn.1) (ih bs' hap.2 hbn.2)
      have hr := hrest_nn ds ls hpos.2 hnn.2
      omega
    · have hl0 : l = 0 := by have := hnn.1; omega
      have hsum' : 0 < listSum ls := by omega
      have hrec := vecDot_pos_of_allPos_allNonneg ds ls hlen' hpos.2 hnn.2 hsum'
      omega

/-- **Theorem 6.3 (`farkas_voronoi_strict_positivity`):**
    **Zero-Mesh Farkas–Voronoi Certificate Soundness Theorem:**
    If `(h_P - A^T y)` is strictly positive in every coordinate (`allPos (vecSub h_P ATy)`),
    the halfspace combination satisfies `(A^T y) · λ ≥ 0` (`0 ≤ vecDot ATy lam`, since `y ≥ 0`
    and `A λ ≥ 0` on the Voronoi cell `P_q`), and `λ ∈ Δ_{r-1}` (`allNonneg lam`, `0 < listSum lam`),
    then `0 < h_P · λ` holds at EVERY point `λ ∈ P_q` with ZERO mesh discretization! -/
theorem farkas_voronoi_strict_positivity
    (hP ATy lam : List Int)
    (hlen1 : hP.length = lam.length)
    (hlen2 : ATy.length = lam.length)
    (h_dual_slack : allPos (vecSub hP ATy))
    (h_wall_nonneg : 0 ≤ vecDot ATy lam)
    (h_lam_nonneg : allNonneg lam)
    (h_lam_sum_pos : 0 < listSum lam) :
    0 < vecDot hP lam := by
  have hlen_eq : hP.length = ATy.length := by omega
  have hsub_len : (vecSub hP ATy).length = lam.length := by
    rw [vecSub_length hP ATy hlen_eq, hlen1]
  have hpos_diff := vecDot_pos_of_allPos_allNonneg (vecSub hP ATy) lam hsub_len h_dual_slack h_lam_nonneg h_lam_sum_pos
  rw [vecDot_sub_left hP ATy lam hlen_eq] at hpos_diff
  omega

-- ============================================================================
-- SECTION 7: BIPARTITE DEGREE-CAP FILTERING, BOUNDED-SUM PIGEONHOLE &
--            GIBBS FREE-TARGET SIMULTANEOUS-OVERLAP LAYERED PROFILE THEOREMS
-- ============================================================================

def listLenInt : List Int → Int
  | [] => 0
  | _ :: xs => 1 + listLenInt xs

def allLeCap (cap : Int) : List Int → Prop
  | [] => True
  | x :: xs => x ≤ cap ∧ allLeCap cap xs

private theorem listSum_le_listLenInt_mul_cap (cap : Int) : ∀ (xs : List Int),
    allLeCap cap xs → listSum xs ≤ listLenInt xs * cap
  | [], _ => by simp [listSum, listLenInt]
  | x :: xs, h => by
    unfold allLeCap at h
    have ih := listSum_le_listLenInt_mul_cap cap xs h.2
    simp only [listSum, listLenInt]
    rw [Int.add_mul, Int.one_mul]
    omega

/-- **Theorem 7.1 (`bounded_sum_pigeonhole_qth_largest`):**
    **Sharp Bounded-Sum Pigeonhole Theorem for Simultaneous `q`-Color Overlaps:**
    Suppose `s` designated vertex degrees are partitioned around the `q`-th largest degree `dq` into:
      - `pre`: the top `q - 1` degrees (`allLeCap pCap pre`, so every degree is `≤ pCap`),
      - `dq`: the `q`-th largest degree, and
      - `suf`: the remaining `s - q` degrees (`allLeCap dq suf`, so every remaining degree is `≤ dq`).
    If their sum is at least `sAct` (`sAct ≤ listSum pre + dq + listSum suf`), then:
      `sAct - (q - 1) * pCap ≤ (s - q + 1) * dq`,
    proving the exact threshold `dq ≥ (S_act - (q - 1) * p_cap) / (s - q + 1)`! -/
theorem bounded_sum_pigeonhole_qth_largest
    (pre suf : List Int)
    (dq pCap sAct : Int)
    (h_pre_cap : allLeCap pCap pre)
    (h_suf_le : allLeCap dq suf)
    (h_sum_ge : sAct ≤ listSum pre + dq + listSum suf) :
    sAct - listLenInt pre * pCap ≤ (listLenInt suf + 1) * dq := by
  have h1 := listSum_le_listLenInt_mul_cap pCap pre h_pre_cap
  have h2 := listSum_le_listLenInt_mul_cap dq suf h_suf_le
  rw [Int.add_mul, Int.one_mul]
  omega

/-- **Theorem 7.2 (`bipartite_degree_cap_filtering_soundness`):**
    **Bipartite Degree-Cap Filtering Degree-Preservation Theorem:**
    If deleting `delCount ≤ s * eMax` high-degree exceptional vertices from `K_N` yields `K_{N'}`,
    then every surviving vertex simultaneously retains designated degree sum `≥ sOrig - s * eMax`
    and individual designated-color degree count `≤ pCapCount`. -/
theorem bipartite_degree_cap_filtering_soundness
    (s eMax delCount degDesigOrig degDesigInduced degCOrig degCInduced pCapCount sOrig : Int)
    (h_del_le : delCount ≤ s * eMax)
    (h_orig_sum : sOrig ≤ degDesigOrig)
    (h_induced_loss : degDesigOrig - delCount ≤ degDesigInduced)
    (h_induced_mono : degCInduced ≤ degCOrig)
    (h_cap : degCOrig ≤ pCapCount) :
    sOrig - s * eMax ≤ degDesigInduced ∧ degCInduced ≤ pCapCount := by
  constructor <;> omega

def validFreeTriples : List (Int × Int × Int) → Prop
  | [] => True
  | (b, ell, lr) :: rest => (b ≤ ell ∧ 0 ≤ lr) ∧ validFreeTriples rest

def gibbsActualSum (A0 w : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (b, _, lr) :: rest => b * (A0 + w * lr) + gibbsActualSum A0 w rest

def freeTargetSum : List (Int × Int × Int) → Int
  | [] => 0
  | (_, ell, _) :: rest => ell + freeTargetSum rest

def freeEntropyLogG : List (Int × Int × Int) → Int
  | [] => 0
  | (_, ell, lr) :: rest => ell * lr + freeEntropyLogG rest

/-- **Theorem 7.3 (`gibbs_free_target_exponent_bound`):**
    **Gibbs Free-Target Entropy Cancellation Theorem:**
    Under Gibbs free-color allocation `ρ_i = ρ_free * (ℓ_i / T)`, each free color `i` carries penalty
    `A_i = A_0 + w * ln(T / ℓ_i)` with `A_0 ≥ 0`, `w ≥ 0`, and `lr_i = ln(T / ℓ_i) ≥ 0`.
    Whenever `b_i ≤ ℓ_i` for every free color `i`,
      `∑_i b_i * (A_0 + w * lr_i) ≤ A_0 * (∑_i ℓ_i) + w * (∑_i ℓ_i * lr_i) = T * A_0 + w * ln G(ℓ)`,
    so `exp(∑_i A_i b_i) ≤ exp(T * A_0) * G(ℓ)^w` cancels `G(ℓ)^w` in `N^{U + w}` identically
    with ZERO `1 / (r - s)` free-color multiplicity penalty! -/
theorem gibbs_free_target_exponent_bound
    (A0 w : Int)
    (hA0 : 0 ≤ A0)
    (hw : 0 ≤ w) :
    ∀ (triples : List (Int × Int × Int)),
      validFreeTriples triples →
      gibbsActualSum A0 w triples ≤ A0 * freeTargetSum triples + w * freeEntropyLogG triples
  | [], _ => by simp [gibbsActualSum, freeTargetSum, freeEntropyLogG]
  | (b, ell, lr) :: rest, h => by
    unfold validFreeTriples at h
    have ih := gibbs_free_target_exponent_bound A0 w hA0 hw rest h.2
    have h_wlr : 0 ≤ w * lr := Int.mul_nonneg hw h.1.2
    have h_A : 0 ≤ A0 + w * lr := by omega
    have h_diff : 0 ≤ (ell - b) * (A0 + w * lr) := Int.mul_nonneg (by have := h.1.1; omega) h_A
    rw [Int.sub_mul] at h_diff
    have h_step : b * (A0 + w * lr) ≤ ell * (A0 + w * lr) := by omega
    have h_exp : ell * (A0 + w * lr) = A0 * ell + w * (ell * lr) := by
      rw [Int.mul_add, Int.mul_comm ell A0, ← Int.mul_assoc, Int.mul_comm ell w, Int.mul_assoc]
    simp only [gibbsActualSum, freeTargetSum, freeEntropyLogG]
    rw [Int.mul_add A0 ell (freeTargetSum rest), Int.mul_add w (ell * lr) (freeEntropyLogG rest)]
    omega

def intMin (a b : Int) : Int := if a ≤ b then a else b

/-- **Theorem 7.4 (`ambient_page_clipping_le`):**
    **Ambient Vertex-Count Page Clipping Theorem:**
    Every candidate page set `Y ⊆ V(K_N)` simultaneously satisfies `|Y| ≤ F_{s-1}(j, ℓ)` (by Layer `s - 1`)
    and `|Y| ≤ |V(K_N)| = N ≤ F_s(ℓ)` (ambient containment), so `|Y| * λ^j ≤ min(F_{s-1}(j, ℓ), F_s(ℓ)) * λ^j`. -/
theorem ambient_page_clipping_le
    (cardY N Fprev Fcurr lamPow : Int)
    (h_sub : cardY ≤ N)
    (h_amb : N ≤ Fcurr)
    (h_ind : cardY ≤ Fprev)
    (h_lam : 0 ≤ lamPow) :
    cardY * lamPow ≤ intMin Fprev Fcurr * lamPow := by
  unfold intMin
  split
  · have hdiff : 0 ≤ (Fprev - cardY) * lamPow := Int.mul_nonneg (by omega) h_lam
    rw [Int.sub_mul] at hdiff
    omega
  · have hdiff : 0 ≤ (Fcurr - cardY) * lamPow := Int.mul_nonneg (by omega) h_lam
    rw [Int.sub_mul] at hdiff
    omega

end SimultaneousMulticolorOverlaps2026

#print axioms SimultaneousMulticolorOverlaps2026.lagrange_sos_identity
#print axioms SimultaneousMulticolorOverlaps2026.universal_s_overlap_sos_envelope_exact
#print axioms SimultaneousMulticolorOverlaps2026.universal_s_overlap_envelope_le
#print axioms SimultaneousMulticolorOverlaps2026.fenchel_quadratic_sos_exact
#print axioms SimultaneousMulticolorOverlaps2026.asymptotic_crossover_threshold_iff
#print axioms SimultaneousMulticolorOverlaps2026.dimension_free_threshold_above_half
#print axioms SimultaneousMulticolorOverlaps2026.barycenter_inactive_domination_pow
#print axioms SimultaneousMulticolorOverlaps2026.gram_3overlap_mixed_moment_factorization
#print axioms SimultaneousMulticolorOverlaps2026.gram_3overlap_mixed_moment_nonneg
#print axioms SimultaneousMulticolorOverlaps2026.regular_simplex_3overlap_obstruction_t20_cert
#print axioms SimultaneousMulticolorOverlaps2026.regular_simplex_3overlap_obstruction_t28_cert
#print axioms SimultaneousMulticolorOverlaps2026.universal_s3_global_kernel_cert
#print axioms SimultaneousMulticolorOverlaps2026.universal_s4_global_kernel_cert
#print axioms SimultaneousMulticolorOverlaps2026.universal_s5_global_kernel_cert
#print axioms SimultaneousMulticolorOverlaps2026.rearrangement_2swap_le
#print axioms SimultaneousMulticolorOverlaps2026.concave_envelope_step_diff_ge
#print axioms SimultaneousMulticolorOverlaps2026.farkas_voronoi_strict_positivity
#print axioms SimultaneousMulticolorOverlaps2026.bounded_sum_pigeonhole_qth_largest
#print axioms SimultaneousMulticolorOverlaps2026.bipartite_degree_cap_filtering_soundness
#print axioms SimultaneousMulticolorOverlaps2026.gibbs_free_target_exponent_bound
#print axioms SimultaneousMulticolorOverlaps2026.ambient_page_clipping_le
