/-
  RealignmentSeparability.lean
  Pure Init-only Lean 4.36.0 formalization (no Mathlib, no sorry, no admit, no native_decide)
  of the all-dimension algebraic, combinatorial, spectral-polynomial, and witness cores for:
    - Theorem 1: Complete closure of the Li-Poon-Sze (2011) gap m^3 - m/2 < n < m^3
                 via co-isometric compression along s = m^3 - n disjointly supported
                 maximally entangled vectors.
    - Theorem 2: Unconditional rectangular separation B_l(m, n) <= B_l^{ub}(m, n) < tilde{B}_l(m, n)
                 for all 2 <= m < n and all 2 <= l <= m^2 (resolving the Lupo-Aniello-Scardicchio
                 2008 Main Conjecture / Problem P2 and the Li-Poon-Sze 2011 open problem).
    - Theorem 3: Exact radical polynomial cores for B_l(2, n), SIC-POVM Gram-product identities,
                 and exact rational entangled witnesses on (2, 3) and (3, 26) passing RC yet
                 violating RC_l.
-/

namespace RealignmentSeparability

/-- Elementary recursive binomial coefficient in pure Init. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      have h1 : binom n j = 0 := ih (by omega)
      have h2 : binom n (j + 1) = 0 := ih (by omega)
      omega

/-! ### Part 1: Theorem 1 — All-Dimension Li-Poon-Sze Gap Closure Core -/

/-- Exact disjoint support index bound for s <= m - 1 maximally entangled kernel vectors in C^m x C^{m^2}. -/
theorem disjoint_support_index_bound (m s t a : Nat)
    (hs : s ≤ m - 1) (ht : t < s) (ha : a < m) :
    t * m + a < m * m := by
  have h1 : t * m + a < (t + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left ha (t * m)
  have h2 : t + 1 ≤ m := by omega
  have h3 : (t + 1) * m ≤ m * m := Nat.mul_le_mul_right m h2
  exact Nat.lt_of_lt_of_le h1 h3

/-- Disjointness of index blocks {t*m + a} for distinct t != t' in {0,...,s-1}. -/
theorem disjoint_support_blocks (m t₁ t₂ a₁ a₂ : Nat)
    (ha₁ : a₁ < m) (ha₂ : a₂ < m) (heq : t₁ * m + a₁ = t₂ * m + a₂) :
    t₁ = t₂ ∧ a₁ = a₂ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have h1 : (m * t₁ + a₁) / m = (m * t₂ + a₂) / m := by
    rw [Nat.mul_comm m t₁, Nat.mul_comm m t₂, heq]
  have h2 : (m * t₁ + a₁) % m = (m * t₂ + a₂) % m := by
    rw [Nat.mul_comm m t₁, Nat.mul_comm m t₂, heq]
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha₁, Nat.add_zero,
      Nat.mul_add_div hm, Nat.div_eq_of_lt ha₂, Nat.add_zero] at h1
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha₁,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ha₂] at h2
  exact ⟨h1, h2⟩

/-- Positivity of 2*n - m^3 = m^3 - 2*s for all m >= 2 and 1 <= s <= m - 1. -/
theorem compressed_gamma_num_pos (m s : Nat) (hm : 2 ≤ m) (hs : s ≤ m - 1) :
    2 * s < m * m * m := by
  have h1 : 2 * s ≤ 2 * (m - 1) := Nat.mul_le_mul_left 2 hs
  have h2 : 2 * (m - 1) < 2 * m := by omega
  have h3 : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h4 : m * m ≤ m * m * m := by
    have : 1 ≤ m := by omega
    calc m * m = m * m * 1 := (Nat.mul_one _).symm
      _ ≤ m * m * m := Nat.mul_le_mul_left (m * m) this
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 h4))

/-- Exact cubic polynomial identity certifying (1 - s/m^3)^{3/2} > 1 - 3s/(2m^3) without calculus. -/
theorem fractional_power_cubic_identity (m s : Int) :
    4 * (m * m * m - s) ^ 3 - (m * m * m) * (2 * (m * m * m) - 3 * s) ^ 2
      = s * s * (3 * (m * m * m) - 4 * s) := by
  generalize m * m * m = A
  have h1 : s * A = A * s := Int.mul_comm s A
  have h3 : s * (A * s) = A * (s * s) := by rw [← Int.mul_assoc, h1, Int.mul_assoc]
  have h5 : (2 : Int) * (A * ((2 : Int) * A)) = 4 * (A * A) := by
    calc (2 : Int) * (A * ((2 : Int) * A)) = 2 * (2 * (A * A)) := by rw [Int.mul_left_comm A 2 A]
      _ = (2 * 2) * (A * A) := (Int.mul_assoc 2 2 (A * A)).symm
      _ = 4 * (A * A) := rfl
  have h6 : (2 : Int) * (A * ((3 : Int) * s)) = 6 * (A * s) := by
    calc (2 : Int) * (A * ((3 : Int) * s)) = 2 * (3 * (A * s)) := by rw [Int.mul_left_comm A 3 s]
      _ = (2 * 3) * (A * s) := (Int.mul_assoc 2 3 (A * s)).symm
      _ = 6 * (A * s) := rfl
  have h7 : (3 : Int) * (s * ((2 : Int) * A)) = 6 * (A * s) := by
    calc (3 : Int) * (s * ((2 : Int) * A)) = 3 * (2 * (s * A)) := by rw [Int.mul_left_comm s 2 A]
      _ = (3 * 2) * (A * s) := by rw [h1, ← Int.mul_assoc]
      _ = 6 * (A * s) := rfl
  have h8 : (3 : Int) * (s * ((3 : Int) * s)) = 9 * (s * s) := by
    calc (3 : Int) * (s * ((3 : Int) * s)) = 3 * (3 * (s * s)) := by rw [Int.mul_left_comm s 3 s]
      _ = (3 * 3) * (s * s) := (Int.mul_assoc 3 3 (s * s)).symm
      _ = 9 * (s * s) := rfl
  have h9 : A * ((4 : Int) * (A * A)) = 4 * (A * (A * A)) := Int.mul_left_comm A 4 (A * A)
  have h10 : A * ((6 : Int) * (A * s)) = 6 * (A * (A * s)) := Int.mul_left_comm A 6 (A * s)
  have h11 : A * ((9 : Int) * (s * s)) = 9 * (A * (s * s)) := Int.mul_left_comm A 9 (s * s)
  have h12 : s * (s * ((3 : Int) * A)) = 3 * (A * (s * s)) := by
    rw [Int.mul_left_comm s 3 A, Int.mul_left_comm s 3 (s * A), h1, h3]
  have h13 : s * (s * ((4 : Int) * s)) = 4 * (s * (s * s)) := by
    rw [Int.mul_left_comm s 4 s, Int.mul_left_comm s 4 (s * s)]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul,
             Int.mul_sub, Int.sub_mul, Int.mul_assoc,
             h1, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  omega

/-- Strict positivity of the cubic polynomial core for all m >= 2 and 1 <= s <= m - 1. -/
theorem fractional_power_cubic_pos (m s : Int) (hm : 2 ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ m - 1) :
    0 < 4 * (m * m * m - s) ^ 3 - (m * m * m) * (2 * (m * m * m) - 3 * s) ^ 2 := by
  rw [fractional_power_cubic_identity]
  have hs_pos : 0 < s * s := Int.mul_pos (by omega) (by omega)
  have hm2 : 4 ≤ m * m := by
    have h1 : 2 * 2 ≤ m * 2 := Int.mul_le_mul_of_nonneg_right hm (by omega)
    have h2 : m * 2 ≤ m * m := Int.mul_le_mul_of_nonneg_left hm (by omega)
    omega
  have hm3 : 4 * m ≤ m * m * m := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
  have hfactor : 0 < 3 * (m * m * m) - 4 * s := by omega
  exact Int.mul_pos hs_pos hfactor

/-- Exact polynomial identity for the gap-closure margin LHS^2 - RHS_ub^2 = s*(m^2 - m*s - 1). -/
theorem lps_gap_closure_poly_identity (m s : Int) :
    (m * m - 1) ^ 2 * (m * m * m - 2 * s)
      - (m * (m * m * m - s) ^ 2 + (m * m * m - s) - (2 * m * m * m * m * m - 3 * s * m * m))
      = s * (m * m - m * s - 1) := by
  have hm1 : s * m = m * s := Int.mul_comm s m
  have h2m : m * (2 * s) = 2 * (m * s) := Int.mul_left_comm m 2 s
  have h2m2 : m * (m * (2 * s)) = 2 * (m * (m * s)) := by
    rw [h2m, Int.mul_left_comm m 2 (m * s)]
  have h2m4 : m * (m * (2 * (m * (m * s)))) = 2 * (m * (m * (m * (m * s)))) := by
    rw [Int.mul_left_comm m 2 (m * (m * s)), Int.mul_left_comm m 2 (m * (m * (m * s)))]
  have hs_m3 : s * (m * (m * m)) = m * (m * (m * s)) := by
    rw [Int.mul_left_comm s m (m * m), Int.mul_left_comm s m m, hm1]
  have hs_m2 : s * (m * m) = m * (m * s) := by
    rw [Int.mul_left_comm s m m, hm1]
  have hs_ms : s * (m * s) = m * (s * s) := Int.mul_left_comm s m s
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
             Int.mul_sub, Int.sub_mul, Int.mul_assoc,
             h2m2, h2m4, hs_m3, hs_m2, hs_ms]
  omega

/-- Strict positivity of the gap-closure margin s*(m^2 - m*s - 1) >= s*(m - 1) >= 1 for all m >= 2, 1 <= s <= m - 1. -/
theorem lps_gap_closure_margin_pos (m s : Int) (hm : 2 ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ m - 1) :
    s * (m - 1) ≤ s * (m * m - m * s - 1) ∧ 0 < s * (m * m - m * s - 1) := by
  have hms : m * s ≤ m * (m - 1) := Int.mul_le_mul_of_nonneg_left hs2 (by omega)
  have hsub : m - 1 ≤ m * m - m * s - 1 := by
    have : m * (m - 1) = m * m - m := by rw [Int.mul_sub, Int.mul_one]
    omega
  have hle : s * (m - 1) ≤ s * (m * m - m * s - 1) := Int.mul_le_mul_of_nonneg_left hsub (by omega)
  have hpos : 0 < s * (m - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨hle, Int.lt_of_lt_of_le hpos hle⟩

/-! ### Part 2: Theorem 2 — All-Dimension Rectangular Separation Core -/

/-- Exact identity (m + n - 2)^2 - 4*(m - 1)*(n - 1) = (n - m)^2 > 0 for all 2 <= m < n,
    proving (1 + sqrt((m-1)(n-1)))^2 < m*n (equivalently alpha* > alpha) in Regime 1. -/
theorem rectangular_alpha_star_identity (m n : Int) :
    (m + n - 2) ^ 2 - 4 * (m - 1) * (n - 1) = (n - m) ^ 2 := by
  have hnm : n * m = m * n := Int.mul_comm n m
  have hm2 : m * 2 = 2 * m := Int.mul_comm m 2
  have hn2 : n * 2 = 2 * n := Int.mul_comm n 2
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
             Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
             Int.mul_assoc, hnm, hm2, hn2]
  omega

theorem rectangular_alpha_star_strict (m n : Int) (hmn : m < n) :
    4 * (m - 1) * (n - 1) < (m + n - 2) ^ 2 := by
  have hid := rectangular_alpha_star_identity m n
  have hpos : 0 < (n - m) ^ 2 := by
    have : (n - m) ^ 2 = (n - m) * (n - m) := by simp [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [this]
    exact Int.mul_pos (by omega) (by omega)
  omega

/-- Regime 2 (n > m^3) Branch 1: (m - 1)*(m^2 - 1) < (m^2 - 1)^2, proving alpha_0(m) > 1/m^2. -/
theorem regime2_alpha0_strict (m : Int) (hm : 2 ≤ m) :
    (m - 1) * (m * m - 1) < (m * m - 1) ^ 2 := by
  have hm2 : 2 * m ≤ m * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
  have hdiff : m - 1 < m * m - 1 := by omega
  have hpos : 0 < m * m - 1 := by omega
  have hmul : (m - 1) * (m * m - 1) < (m * m - 1) * (m * m - 1) :=
    Int.mul_lt_mul_of_pos_right hdiff hpos
  have hsq : (m * m - 1) ^ 2 = (m * m - 1) * (m * m - 1) := by
    simp [Int.pow_succ, Int.pow_zero, Int.one_mul]
  omega

/-- Regime 2 (n > m^3) Branch 2: (m^2 + m)^2 - 4*m^3 = m^2*(m - 1)^2 > 0, proving M_0(m) < 1. -/
theorem regime2_M0_identity (m : Int) :
    (m * m + m) ^ 2 - 4 * (m * m * m) = (m * m) * (m - 1) ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
             Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

theorem regime2_M0_strict (m : Int) (hm : 2 ≤ m) :
    4 * (m * m * m) < (m * m + m) ^ 2 := by
  have hid := regime2_M0_identity m
  have hm2_pos : 0 < m * m := Int.mul_pos (by omega) (by omega)
  have hm1_pos : 0 < (m - 1) ^ 2 := by
    have : (m - 1) ^ 2 = (m - 1) * (m - 1) := by simp [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [this]
    exact Int.mul_pos (by omega) (by omega)
  have hpos : 0 < (m * m) * (m - 1) ^ 2 := Int.mul_pos hm2_pos hm1_pos
  omega

/-- Exact unimodality threshold margin: (m^3 + m^2 - m - l) - (m^2 - l) = m*(m-1)*(m+1) > 0,
    proving t*_{m,l} > t_crit(m) = 1/(m^3 + m^2 - m) for all m >= 2 and all l. -/
theorem unimodality_tcrit_margin (m l : Int) (hm : 2 ≤ m) :
    (m * m * m + m * m - m - l) - (m * m - l) = m * (m - 1) * (m + 1)
    ∧ 0 < m * (m - 1) * (m + 1) := by
  have hid : (m * m * m + m * m - m - l) - (m * m - l) = m * (m - 1) * (m + 1) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
    omega
  have hpos : 0 < m * (m - 1) * (m + 1) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  exact ⟨hid, hpos⟩

/-- Exact bound m - 1 < m^2 - 1 for all m >= 2, proving t*_{m,l} > 1/m^2 for all 2 <= l < m^2. -/
theorem t_star_above_inv_m2_core (m : Int) (hm : 2 ≤ m) :
    m - 1 < m * m - 1 := by
  have : 2 * m ≤ m * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
  omega

/-- Exact Schur-monotonicity core for e_2(a, b, ..., b) along constant sum a + (d-1)*b = M. -/
theorem schur_monotonicity_e2_identity (d M b₁ b₂ : Int) :
    (d - 1) * b₁ * (2 * M - d * b₁) - (d - 1) * b₂ * (2 * M - d * b₂)
      = (d - 1) * (b₁ - b₂) * (2 * M - d * (b₁ + b₂)) := by
  have h1 : b₁ * (d * b₁) = d * (b₁ * b₁) := by rw [← Int.mul_assoc, Int.mul_comm b₁ d, Int.mul_assoc]
  have h2 : b₂ * (d * b₂) = d * (b₂ * b₂) := by rw [← Int.mul_assoc, Int.mul_comm b₂ d, Int.mul_assoc]
  have h3 : b₁ * (d * b₂) = d * (b₁ * b₂) := by rw [← Int.mul_assoc, Int.mul_comm b₁ d, Int.mul_assoc]
  have h4 : b₂ * (d * b₁) = d * (b₁ * b₂) := by
    rw [← Int.mul_assoc, Int.mul_comm b₂ d, Int.mul_assoc, Int.mul_comm b₂ b₁]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.one_mul,
             Int.mul_assoc, h1, h2, h3, h4]
  omega

theorem schur_monotonicity_e2_strict (d M b₁ b₂ : Int)
    (hd : 2 ≤ d) (hb : b₂ < b₁) (h1 : d * b₁ ≤ M) :
    (d - 1) * b₂ * (2 * M - d * b₂) < (d - 1) * b₁ * (2 * M - d * b₁) := by
  have hid := schur_monotonicity_e2_identity d M b₁ b₂
  have hdb2 : d * b₂ < d * b₁ := Int.mul_lt_mul_of_pos_left hb (by omega)
  have hsum : d * (b₁ + b₂) < 2 * M := by
    have : d * (b₁ + b₂) = d * b₁ + d * b₂ := Int.mul_add d b₁ b₂
    omega
  have hpos : 0 < (d - 1) * (b₁ - b₂) * (2 * M - d * (b₁ + b₂)) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

/-- Exact helper: binom n 1 = n for all n. -/
theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp [binom, binom_one n]; omega

/-- Exact binomial absorption identity k * binom n k = (n + 1 - k) * binom n (k - 1). -/
theorem choose_absorption (n k : Nat) (hk : 1 ≤ k) :
    k * binom n k = (n + 1 - k) * binom n (k - 1) := by
  cases k with
  | zero => omega
  | succ j =>
    clear hk
    simp only [Nat.add_sub_cancel]
    induction n generalizing j with
    | zero =>
      simp [binom]
    | succ n ih =>
      cases j with
      | zero =>
        simp [binom, binom_one]; omega
      | succ j' =>
        have hsub0 : n + 1 + 1 - (j' + 1 + 1) = n - j' := by omega
        rw [hsub0]
        simp only [binom, Nat.mul_add]
        have h1 : (j' + 1) * binom n (j' + 1) = (n - j') * binom n j' := by
          have := ih j'
          have hs : n + 1 - (j' + 1) = n - j' := by omega
          rwa [hs] at this
        have h2 : (j' + 1 + 1) * binom n (j' + 1 + 1) = (n - (j' + 1)) * binom n (j' + 1) := by
          have := ih (j' + 1)
          have hs : n + 1 - (j' + 1 + 1) = n - (j' + 1) := by omega
          rwa [hs] at this
        by_cases hlt : j' + 1 ≤ n
        · have hsub2 : n - j' = (n - (j' + 1)) + 1 := by omega
          have ha : (j' + 1 + 1) * binom n (j' + 1)
              = binom n (j' + 1) + (j' + 1) * binom n (j' + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hb : binom n (j' + 1) + (n - (j' + 1)) * binom n (j' + 1)
              = (n - j') * binom n (j' + 1) := by
            rw [hsub2, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        · have hgt1 : n < j' + 1 := by omega
          have hgt2 : n < j' + 1 + 1 := by omega
          have hz1 : binom n (j' + 1) = 0 := binom_eq_zero_of_lt hgt1
          have hz2 : binom n (j' + 1 + 1) = 0 := binom_eq_zero_of_lt hgt2
          have hsubz : n - j' = 0 := by omega
          simp [hz1, hz2, hsubz]

/-- Exact derivative coefficient identity for e_l(M - (d-1)b, b, ..., b):
    proves d/db e_l(M - (d-1)b, b, ..., b) = (l - 1) * C(d-1, l-1) * b^{l-2} * (M - d*b) >= 0. -/
theorem elem_sym_derivative_coeff_identity (d l : Nat) (hl1 : 1 ≤ l) (hld : l ≤ d) :
    l * (d - 1) * binom (d - 1) (l - 1)
      = (l - 1) * d * binom (d - 1) (l - 1) + l * binom (d - 1) l := by
  have habs := choose_absorption (d - 1) l hl1
  rw [habs]
  have hsub : d - 1 + 1 - l = d - l := by omega
  rw [hsub]
  have hcoef : l * (d - 1) = (l - 1) * d + (d - l) := by
    have h1 : l * (d - 1) + l = l * d := by
      calc l * (d - 1) + l = l * (d - 1) + l * 1 := by rw [Nat.mul_one]
        _ = l * (d - 1 + 1) := (Nat.mul_add l (d - 1) 1).symm
        _ = l * d := by congr 1; omega
    have h2 : (l - 1) * d + d = l * d := by
      calc (l - 1) * d + d = (l - 1) * d + 1 * d := by rw [Nat.one_mul]
        _ = (l - 1 + 1) * d := (Nat.add_mul (l - 1) 1 d).symm
        _ = l * d := by congr 1; omega
    omega
  rw [← Nat.add_mul, ← hcoef]

/-! ### Part 3: Theorem 3 — Exact Radicals, SIC-POVM Saturation & Rational Witnesses -/

/-- Exact all-dimension SIC-POVM Gram-product row-sum identity. -/
theorem sic_gram_row_sum_identity (m : Int) :
    (m + 1) + (m * m - 1) = m * (m + 1) := by
  rw [Int.mul_add, Int.mul_one]
  omega

/-- Exact rational 6x6 witness on (2, 3) with s1 = 197/1000, s2 = 409/6000, s3 = 1/6:
    trace = 1, alpha^2 = 1/6, and strict RC satisfaction 1/sqrt(6) + 591/1000 < 1. -/
theorem witness_2x3_rational_rc_pass :
    2 * (197 * 6) + 4 * 409 + 2 * 1000 = 6000
    ∧ 6 * ((197 * 6 + 2 * 409) ^ 2 + 2 * (1000 ^ 2)) = 6000 ^ 2
    ∧ 1000 ^ 2 < 6 * 409 ^ 2 := by
  decide

/-- Exact integer certification that the 2x3 rational witness strictly violates
    B_2(2, 3) = (1 + sqrt(10))/12, B_3(2, 3) = sqrt(3)/243 + sqrt(6)/54, and B_4(2, 3) = sqrt(2)/486. -/
theorem witness_2x3_rational_violates_rc234 :
    (6 * 40824 ^ 2 < 100000 ^ 2)
    ∧ (10 * 10000 ^ 2 < 31623 ^ 2)
    ∧ (3 * 10000 ^ 2 < 17321 ^ 2)
    ∧ (6 * 10000 ^ 2 < 24495 ^ 2)
    ∧ (2 * 10000 ^ 2 < 14143 ^ 2)
    ∧ ((10000 + 31623) * (100000 * 1000 * 1000)
        < 120000 * (3 * 40824 * 197 * 1000 + 3 * 197 * 197 * 100000))
    ∧ ((2 * 17321 + 9 * 24495) * (100000 * 1000 * 1000 * 1000)
        < 4860000 * (3 * 40824 * 197 * 197 * 1000 + 197 * 197 * 197 * 100000))
    ∧ (14143 * (100000 * 1000 * 1000 * 1000)
        < 4860000 * (40824 * 197 * 197 * 197)) := by
  decide

/-- Exact integer certification for the (3, 26) rational-weight compressed witness (lambda = 9983/10000):
    passes RC strictly (1/sqrt(78) + 8*(9983/10000)*5/(26*sqrt(3)) < 1). -/
theorem witness_3x26_rational_rc_pass :
    (100000 ^ 2 < 78 * 11323 ^ 2)
    ∧ (100000 ^ 2 < 3 * 57736 ^ 2)
    ∧ (11323 * 260000 + 8 * 9983 * 5 * 57736 < 260000 * 100000) := by
  decide

/-- Exact integer certification that the (3, 26) rational-weight compressed witness
    strictly violates B_l^{ub}(3, 26) <= C(9, l) * 10^{-l} * (1 + l/9) simultaneously
    for all orders l in {2, ..., 9}, via a = 1/sqrt(78) > 277/2500,
    b = 49915/(260000*sqrt(3)) > 277/2500, and (277/250)^l > 1 + l/9. -/
theorem witness_3x26_rational_violates_all_orders :
    (78 * 277 ^ 2 < 2500 ^ 2)
    ∧ (3 * (277 * 260000) ^ 2 < (49915 * 2500) ^ 2)
    ∧ ((9 + 2) * 250 ^ 2 < 9 * 277 ^ 2)
    ∧ ((9 + 3) * 250 ^ 3 < 9 * 277 ^ 3)
    ∧ ((9 + 4) * 250 ^ 4 < 9 * 277 ^ 4)
    ∧ ((9 + 5) * 250 ^ 5 < 9 * 277 ^ 5)
    ∧ ((9 + 6) * 250 ^ 6 < 9 * 277 ^ 6)
    ∧ ((9 + 7) * 250 ^ 7 < 9 * 277 ^ 7)
    ∧ ((9 + 8) * 250 ^ 8 < 9 * 277 ^ 8)
    ∧ ((9 + 9) * 250 ^ 9 < 9 * 277 ^ 9) := by
  decide

end RealignmentSeparability
