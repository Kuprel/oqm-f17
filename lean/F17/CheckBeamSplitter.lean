module

public import F17.Defs

/-!
# F17, checks of the definitions: the balanced beam splitter

The matrix elements `beamSplitter j k m n = ⟨m, n|U|j, k⟩` of `Defs.lean` are those of
`U = exp(π/4 (a† b - a b†))`, which fixes the vacuum and satisfies `U a† U† = (a† - b†)/√2` and
`U b† U† = (a† + b†)/√2`:
* `beamSplitter_vacuum`: `U|0, 0⟩ = |0, 0⟩`;
* `beamSplitter_creation_left`: `√(j+1) U|j+1, k⟩ = (a† - b†)/√2 U|j, k⟩`;
* `beamSplitter_creation_right`: `√(k+1) U|j, k+1⟩ = (a† + b†)/√2 U|j, k⟩`;
* `beamSplitter_unique`: these relations determine the matrix.
In matrix elements `⟨m, n|a† = √m ⟨m-1, n|` and `⟨m, n|b† = √n ⟨m, n-1|`; when `m = 0` or `n = 0`
the term is absent, as its factor `√0` vanishes.
-/

open scoped ComplexOrder Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-- The coefficient of `X^m` in `(X - 1)^j (X + 1)^k`. -/
def splitCoeff (j k m : ℕ) : ℝ := ((X - 1) ^ j * (X + 1) ^ k : ℝ[X]).coeff m

lemma splitCoeff_eq_zero {j k m : ℕ} (h : j + k < m) : splitCoeff j k m = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ h)
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    rw [← C_1, natDegree_X_sub_C, mul_one]
  · refine natDegree_pow_le.trans ?_
    rw [← C_1, natDegree_X_add_C, mul_one]

lemma splitCoeff_left_zero (j k : ℕ) : splitCoeff (j + 1) k 0 = -splitCoeff j k 0 := by
  have : ((X - 1) ^ (j + 1) * (X + 1) ^ k : ℝ[X]) =
      X * ((X - 1) ^ j * (X + 1) ^ k) - (X - 1) ^ j * (X + 1) ^ k := by ring
  rw [splitCoeff, this, coeff_sub, coeff_X_mul_zero, zero_sub, splitCoeff]

lemma splitCoeff_left_succ (j k m : ℕ) :
    splitCoeff (j + 1) k (m + 1) = splitCoeff j k m - splitCoeff j k (m + 1) := by
  have : ((X - 1) ^ (j + 1) * (X + 1) ^ k : ℝ[X]) =
      X * ((X - 1) ^ j * (X + 1) ^ k) - (X - 1) ^ j * (X + 1) ^ k := by ring
  rw [splitCoeff, this, coeff_sub, coeff_X_mul, splitCoeff, splitCoeff]

lemma splitCoeff_right_zero (j k : ℕ) : splitCoeff j (k + 1) 0 = splitCoeff j k 0 := by
  have : ((X - 1) ^ j * (X + 1) ^ (k + 1) : ℝ[X]) =
      X * ((X - 1) ^ j * (X + 1) ^ k) + (X - 1) ^ j * (X + 1) ^ k := by ring
  rw [splitCoeff, this, coeff_add, coeff_X_mul_zero, zero_add, splitCoeff]

lemma splitCoeff_right_succ (j k m : ℕ) :
    splitCoeff j (k + 1) (m + 1) = splitCoeff j k m + splitCoeff j k (m + 1) := by
  have : ((X - 1) ^ j * (X + 1) ^ (k + 1) : ℝ[X]) =
      X * ((X - 1) ^ j * (X + 1) ^ k) + (X - 1) ^ j * (X + 1) ^ k := by ring
  rw [splitCoeff, this, coeff_add, coeff_X_mul, splitCoeff, splitCoeff]

/-- The common factor of the matrix elements in the ladder relations. -/
def splitScale (j k m n : ℕ) : ℝ := √(m ! * n ! / (j ! * k !)) / √2 ^ (j + k)

lemma beamSplitter_eq {j k m n : ℕ} (h : m + n = j + k) :
    beamSplitter j k m n = ((splitScale j k m n * splitCoeff j k m : ℝ) : ℂ) := by
  rw [beamSplitter, ite_eq_left h]
  rfl

lemma beamSplitter_eq_zero {j k m n : ℕ} (h : m + n ≠ j + k) : beamSplitter j k m n = 0 := by
  rw [beamSplitter, ite_eq_right h]

/-- `√(m+1)` times a root with `m!` in the numerator. -/
lemma sqrt_succ_fact_left (m : ℕ) (c d : ℝ) :
    √(m + 1) * √(m ! * c / d) = √((m + 1)! * c / d) := by
  rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring_nf

lemma splitScale_m (j k m n : ℕ) :
    √(m + 1) * splitScale j k m n = splitScale j k (m + 1) n := by
  rw [splitScale, splitScale, ← mul_div_assoc, sqrt_succ_fact_left]

lemma splitScale_n (j k m n : ℕ) :
    √(n + 1) * splitScale j k m n = splitScale j k m (n + 1) := by
  rw [splitScale, splitScale, ← mul_div_assoc, mul_comm (m ! : ℝ), sqrt_succ_fact_left,
    mul_comm (m ! : ℝ)]

lemma splitScale_j (j k m n : ℕ) :
    √(j + 1) * splitScale (j + 1) k m n = splitScale j k m n / √2 := by
  have h : (0 : ℝ) < j + 1 := by positivity
  rw [splitScale, splitScale, ← mul_div_assoc, ← Real.sqrt_mul h.le, div_div, ← pow_succ,
    show j + 1 + k = j + k + 1 by ring]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

lemma splitScale_k (j k m n : ℕ) :
    √(k + 1) * splitScale j (k + 1) m n = splitScale j k m n / √2 := by
  have h : (0 : ℝ) < k + 1 := by positivity
  rw [splitScale, splitScale, ← mul_div_assoc, ← Real.sqrt_mul h.le, div_div, ← pow_succ,
    show j + (k + 1) = j + k + 1 by ring]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

/-- The matrix elements of `a† U`. -/
lemma creation_a (j k m n : ℕ) (h : m + n = j + k + 1) :
    ((√m : ℝ) : ℂ) * beamSplitter j k (m - 1) n =
      ((splitScale j k m n * (if m = 0 then 0 else splitCoeff j k (m - 1)) : ℝ) : ℂ) := by
  rcases m with - | m
  · simp
  · rw [Nat.add_sub_cancel, beamSplitter_eq (by omega), ite_eq_right (Nat.succ_ne_zero m),
      ← Complex.ofReal_mul, ← mul_assoc, ← splitScale_m]
    push_cast
    rfl

/-- The matrix elements of `b† U`. -/
lemma creation_b (j k m n : ℕ) (h : m + n = j + k + 1) :
    ((√n : ℝ) : ℂ) * beamSplitter j k m (n - 1) =
      ((splitScale j k m n * splitCoeff j k m : ℝ) : ℂ) := by
  rcases n with - | n
  · rw [splitCoeff_eq_zero (by omega)]
    simp
  · rw [Nat.add_sub_cancel, beamSplitter_eq (by omega), ← Complex.ofReal_mul, ← mul_assoc,
      ← splitScale_n]
    push_cast
    rfl

lemma creation_a_zero (j k m n : ℕ) (h : m + n ≠ j + k + 1) :
    ((√m : ℝ) : ℂ) * beamSplitter j k (m - 1) n = 0 := by
  rcases m with - | m
  · simp
  · rw [Nat.add_sub_cancel, beamSplitter_eq_zero (by omega), mul_zero]

lemma creation_b_zero (j k m n : ℕ) (h : m + n ≠ j + k + 1) :
    ((√n : ℝ) : ℂ) * beamSplitter j k m (n - 1) = 0 := by
  rcases n with - | n
  · simp
  · rw [Nat.add_sub_cancel, beamSplitter_eq_zero (by omega), mul_zero]

/-- `U|0, 0⟩ = |0, 0⟩`. -/
theorem beamSplitter_vacuum (m n : ℕ) :
    beamSplitter 0 0 m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  by_cases h : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [beamSplitter]
  · rw [ite_eq_right h, beamSplitter_eq_zero (by omega)]

/-- `U a† = (a† - b†)/√2 U`, applied to `|j, k⟩`. -/
theorem beamSplitter_creation_left (j k m n : ℕ) :
    ((√(j + 1) : ℝ) : ℂ) * beamSplitter (j + 1) k m n =
      (((√m : ℝ) : ℂ) * beamSplitter j k (m - 1) n -
        ((√n : ℝ) : ℂ) * beamSplitter j k m (n - 1)) / (√2 : ℝ) := by
  by_cases h : m + n = j + k + 1
  · rw [creation_a j k m n h, creation_b j k m n h, beamSplitter_eq (by omega),
      ← Complex.ofReal_mul, ← mul_assoc, splitScale_j, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    congr 1
    rcases m with - | m
    · rw [splitCoeff_left_zero]
      simp
      ring
    · rw [splitCoeff_left_succ, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      ring
  · rw [creation_a_zero j k m n h, creation_b_zero j k m n h, beamSplitter_eq_zero (by omega)]
    simp

/-- `U b† = (a† + b†)/√2 U`, applied to `|j, k⟩`. -/
theorem beamSplitter_creation_right (j k m n : ℕ) :
    ((√(k + 1) : ℝ) : ℂ) * beamSplitter j (k + 1) m n =
      (((√m : ℝ) : ℂ) * beamSplitter j k (m - 1) n +
        ((√n : ℝ) : ℂ) * beamSplitter j k m (n - 1)) / (√2 : ℝ) := by
  by_cases h : m + n = j + k + 1
  · rw [creation_a j k m n h, creation_b j k m n h, beamSplitter_eq (by omega),
      ← Complex.ofReal_mul, ← mul_assoc, splitScale_k, ← Complex.ofReal_add, ← Complex.ofReal_div]
    congr 1
    rcases m with - | m
    · rw [splitCoeff_right_zero]
      simp
      ring
    · rw [splitCoeff_right_succ, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      ring
  · rw [creation_a_zero j k m n h, creation_b_zero j k m n h, beamSplitter_eq_zero (by omega)]
    simp

/-- The action on the vacuum and the two creation relations determine the beam splitter. -/
theorem beamSplitter_unique (F : ℕ → ℕ → ℕ → ℕ → ℂ)
    (h0 : ∀ m n, F 0 0 m n = if m = 0 ∧ n = 0 then 1 else 0)
    (h1 : ∀ j k m n : ℕ, ((√(j + 1) : ℝ) : ℂ) * F (j + 1) k m n =
      (((√m : ℝ) : ℂ) * F j k (m - 1) n - ((√n : ℝ) : ℂ) * F j k m (n - 1)) / (√2 : ℝ))
    (h2 : ∀ j k m n : ℕ, ((√(k + 1) : ℝ) : ℂ) * F j (k + 1) m n =
      (((√m : ℝ) : ℂ) * F j k (m - 1) n + ((√n : ℝ) : ℂ) * F j k m (n - 1)) / (√2 : ℝ)) :
    F = beamSplitter := by
  have hs : ∀ j : ℕ, ((√(j + 1) : ℝ) : ℂ) ≠ 0 := fun j => by
    rw [Complex.ofReal_ne_zero]
    positivity
  funext j k
  induction j with
  | zero =>
    induction k with
    | zero =>
      funext m n
      rw [h0, beamSplitter_vacuum]
    | succ k ih =>
      funext m n
      refine mul_left_cancel₀ (hs k) ?_
      rw [h2, beamSplitter_creation_right, ih]
  | succ j ih =>
    funext m n
    refine mul_left_cancel₀ (hs j) ?_
    rw [h1, beamSplitter_creation_left, ih]

/-- `⟨1, 1|U|0, 2⟩ = 1/√2`: the division under the root in `beamSplitter` is a real division. -/
theorem beamSplitter_zero_two : beamSplitter 0 2 1 1 = ((1 / √2 : ℝ) : ℂ) := by
  have h : ((X + 1) ^ 2 : ℝ[X]).coeff 1 = 2 := by
    rw [coeff_X_add_one_pow]; norm_num
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [beamSplitter, Nat.factorial, h, h2]

/-- The Hong-Ou-Mandel effect: `⟨1, 1|U|1, 1⟩ = 0`. -/
theorem beamSplitter_hongOuMandel : beamSplitter 1 1 1 1 = 0 := by
  have h : ((X - 1) ^ 1 * (X + 1) ^ 1 : ℝ[X]) = X ^ 2 - 1 := by ring
  simp only [beamSplitter, h, coeff_sub, coeff_X_pow, coeff_one]
  norm_num

end F17
