module

public import F17.Defs

/-!
# F17, checks of the definitions: the displacement operator

The matrix `displacement α` of `Defs.lean` is the displacement operator `D(α) = exp(α a† - α* a)`:
* `displacement_vacuum`: `⟨0|D(α)|0⟩ = e^{-|α|²/2}`;
* `displacement_annihilation`: `a D(α) = D(α) (a + α)`, in matrix elements
  `√(m+1) D(m+1, n) = √n D(m, n-1) + α D(m, n)`;
* `displacement_creation`: `D(α) a† = (a† - α*) D(α)`, in matrix elements
  `√(n+1) D(m, n+1) = √m D(m-1, n) - α* D(m, n)`;
* `displacement_unique`: these relations determine the matrix.
(When `n = 0` or `m = 0` the term with `n - 1` or `m - 1` is absent: its factor `√0` vanishes.)
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-! ### The ladder relations of the displacement operator -/

/-- `x^(m-k)/(m-k)!` for `k ≤ m`, and `0` for `k > m`. -/
def powDiv (x : ℂ) (m k : ℕ) : ℂ := if k ≤ m then x ^ (m - k) / (m - k)! else 0

lemma powDiv_of_lt (x : ℂ) {m k : ℕ} (h : m < k) : powDiv x m k = 0 := ite_eq_right (by omega)

lemma powDiv_succ_succ (x : ℂ) (m k : ℕ) : powDiv x (m + 1) (k + 1) = powDiv x m k := by
  simp [powDiv]

/-- The derivative rule behind the ladder relations. -/
lemma succ_mul_powDiv (x : ℂ) (m k : ℕ) :
    (m + 1 : ℂ) * powDiv x (m + 1) k = k * powDiv x (m + 1) k + x * powDiv x m k := by
  rcases lt_trichotomy k (m + 1) with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h)
    have e1 : k + d + 1 - k = d + 1 := by omega
    have e2 : k + d - k = d := by omega
    simp only [powDiv, ite_eq_left (show k ≤ k + d + 1 by omega),
      ite_eq_left (show k ≤ k + d by omega), e1, e2, Nat.factorial_succ]
    push_cast
    have h1 : (d ! : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    have h2 : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast d.succ_ne_zero
    field_simp
    ring
  · simp [powDiv]
  · rw [powDiv_of_lt x h, powDiv_of_lt x (by omega)]
    simp

/-- The coefficient of `u^m v^n` in `exp(uv + xu + yv)`, summed up to `k < N`. -/
def redSum (x y : ℂ) (m n N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, powDiv x m k * powDiv y n k / k !

lemma redSum_eq (x y : ℂ) {m n N : ℕ} (h : min m n < N) :
    redSum x y m n N = redSum x y m n (min m n + 1) := by
  refine (Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rcases min_lt_iff.1 (show min m n < k by omega) with h' | h'
  · simp [powDiv_of_lt x h']
  · simp [powDiv_of_lt y h']

lemma redSum_symm (x y : ℂ) (m n N : ℕ) : redSum x y m n N = redSum y x n m N :=
  Finset.sum_congr rfl fun k _ => by rw [mul_comm (powDiv x m k)]

lemma redSum_succ_zero (x y : ℂ) (m N : ℕ) :
    (m + 1 : ℂ) * redSum x y (m + 1) 0 N = x * redSum x y m 0 N := by
  unfold redSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with - | k
  · have := succ_mul_powDiv x m 0
    rw [Nat.cast_zero, zero_mul, zero_add] at this
    linear_combination (powDiv y 0 0 / (0 ! : ℂ)) * this
  · simp [powDiv_of_lt y (Nat.succ_pos k)]

lemma redSum_succ_succ (x y : ℂ) (m n N : ℕ) :
    (m + 1 : ℂ) * redSum x y (m + 1) (n + 1) (N + 1) =
      redSum x y m n N + x * redSum x y m (n + 1) (N + 1) := by
  have h1 : (m + 1 : ℂ) * redSum x y (m + 1) (n + 1) (N + 1) =
      ∑ k ∈ Finset.range (N + 1), (k : ℂ) * powDiv x (m + 1) k * powDiv y (n + 1) k / k ! +
        x * redSum x y m (n + 1) (N + 1) := by
    unfold redSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (powDiv y (n + 1) k / (k ! : ℂ)) * succ_mul_powDiv x m k
  rw [h1, Finset.sum_range_succ']
  congr 1
  rw [Nat.cast_zero, zero_mul, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [powDiv_succ_succ, powDiv_succ_succ, Nat.factorial_succ]
  push_cast
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  field_simp

/-- `displacement` without the Gaussian factor, for two independent arguments. -/
def polyDisp (x y : ℂ) (m n : ℕ) : ℂ := (√(m ! * n !) : ℝ) * redSum x y m n (min m n + 1)

lemma displacement_eq (α : ℂ) (m n : ℕ) :
    displacement α m n = Real.exp (-‖α‖ ^ 2 / 2) * polyDisp α (-star α) m n := by
  unfold displacement polyDisp redSum
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [powDiv, powDiv, ite_eq_left (by omega), ite_eq_left (by omega)]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((m - k)! : ℂ) ≠ 0 := by exact_mod_cast (m - k).factorial_ne_zero
  have h3 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  field_simp

lemma polyDisp_symm (x y : ℂ) (m n : ℕ) : polyDisp x y m n = polyDisp y x n m := by
  unfold polyDisp
  rw [redSum_symm, min_comm, mul_comm (m ! : ℝ)]

lemma sqrt_succ_mul (m : ℕ) (c : ℝ) :
    √(m + 1) * √((m + 1)! * c) = (m + 1) * √(m ! * c) := by
  have h : (0 : ℝ) ≤ m + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, Real.sqrt_mul (by positivity), ← mul_assoc]
  push_cast
  rw [Real.mul_self_sqrt h]

lemma sqrt_mul_succ (n : ℕ) (c : ℝ) : √(n + 1) * √(c * n !) = √(c * (n + 1)!) := by
  rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring_nf

lemma polyDisp_ladder (x y : ℂ) (m n : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * polyDisp x y (m + 1) n =
      ((√n : ℝ) : ℂ) * polyDisp x y m (n - 1) + x * polyDisp x y m n := by
  have key : ((√(m + 1) : ℝ) : ℂ) * polyDisp x y (m + 1) n =
      ((√(m ! * n !) : ℝ) : ℂ) * ((m + 1 : ℂ) * redSum x y (m + 1) n (min (m + 1) n + 1)) := by
    unfold polyDisp
    rw [← mul_assoc, ← Complex.ofReal_mul, sqrt_succ_mul]
    push_cast
    ring
  rw [key]
  rcases n with - | n
  · rw [redSum_succ_zero]
    unfold polyDisp
    simp
    ring
  · have e : min (m + 1) (n + 1) = min m n + 1 := by omega
    rw [e, redSum_succ_succ, redSum_eq x y (show min m (n + 1) < min m n + 1 + 1 by omega)]
    unfold polyDisp
    rw [Nat.add_sub_cancel, ← mul_assoc ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ), ← Complex.ofReal_mul]
    push_cast
    rw [← Complex.ofReal_mul, sqrt_mul_succ]
    ring

/-- `⟨0|D(α)|0⟩ = e^{-|α|²/2}`. -/
theorem displacement_vacuum (α : ℂ) :
    displacement α 0 0 = Real.exp (-‖α‖ ^ 2 / 2) := by
  simp [displacement]

/-- `a D(α) = D(α) (a + α)`, in matrix elements. -/
theorem displacement_annihilation (α : ℂ) (m n : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * displacement α (m + 1) n =
      ((√n : ℝ) : ℂ) * displacement α m (n - 1) + α * displacement α m n := by
  rw [displacement_eq, displacement_eq, displacement_eq]
  linear_combination (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * polyDisp_ladder α (-star α) m n

/-- `D(α) a† = (a† - α*) D(α)`, in matrix elements. -/
theorem displacement_creation (α : ℂ) (m n : ℕ) :
    ((√(n + 1) : ℝ) : ℂ) * displacement α m (n + 1) =
      ((√m : ℝ) : ℂ) * displacement α (m - 1) n - star α * displacement α m n := by
  rw [displacement_eq, displacement_eq, displacement_eq, polyDisp_symm _ _ m, polyDisp_symm _ _ _ n,
    polyDisp_symm _ _ m n]
  linear_combination (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * polyDisp_ladder (-star α) α n m

lemma sqrt_succ_ne_zero (m : ℕ) : ((√(m + 1) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  positivity

/-- The vacuum element and the ladder relations determine the displacement operator. -/
theorem displacement_unique (α : ℂ) (F : ℕ → ℕ → ℂ) (h0 : F 0 0 = Real.exp (-‖α‖ ^ 2 / 2))
    (h1 : ∀ m n : ℕ, ((√(m + 1) : ℝ) : ℂ) * F (m + 1) n =
      ((√n : ℝ) : ℂ) * F m (n - 1) + α * F m n)
    (h2 : ∀ m n : ℕ, ((√(n + 1) : ℝ) : ℂ) * F m (n + 1) =
      ((√m : ℝ) : ℂ) * F (m - 1) n - star α * F m n) :
    F = displacement α := by
  funext m
  induction m with
  | zero =>
    funext n
    induction n with
    | zero => rw [h0, displacement_vacuum]
    | succ n ih =>
      refine mul_left_cancel₀ (sqrt_succ_ne_zero n) ?_
      rw [h2, displacement_creation, ih]
  | succ m ih =>
    funext n
    refine mul_left_cancel₀ (sqrt_succ_ne_zero m) ?_
    rw [h1, displacement_annihilation, ih]

end F17
