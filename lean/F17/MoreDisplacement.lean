module

public import F17.DefsMore
public import F17.CheckDisplacement

/-!
# F17, the displacement operator is `exp(α a† - α* a)`

Let `A = α a† - α* a`. Its row `m` has the entries `α √m` at `m - 1` and `-α* √(m + 1)` at `m + 1`
(`tsum_dispGenerator_mul`), so the matrix powers `A^k` are finite sums. The matrix elements of
`D(tα)`, with `α*` replaced by `t α*`, are an entire function of `t ∈ ℂ` (`dispEntire`): a Gaussian
times a polynomial. It satisfies `d/dt D(tα) = A D(tα)` (`hasDerivAt_dispEntire`, from the ladder
relations of `polyDisp`), so its `k`-th derivative is `A^k D(tα)` (`iteratedDeriv_dispEntire`),
which is `A^k` at `t = 0`. The Taylor series of an entire function converges everywhere; at
`t = 1` it is `∑ₖ ⟨m|A^k|n⟩ / k! = ⟨m|D(α)|n⟩` (`displacementIsExp`).
-/

open scoped Nat

@[expose] public noncomputable section

namespace F17

/-! ### The generator and its powers -/

lemma dispGenerator_eq_zero (α : ℂ) {m l : ℕ} (h1 : l ≠ m - 1) (h2 : l ≠ m + 1) :
    dispGenerator α m l = 0 := by
  simp only [dispGenerator, creation, annihilation]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

lemma dispGenerator_pred (α : ℂ) (m : ℕ) :
    dispGenerator α m (m - 1) = α * ((√m : ℝ) : ℂ) := by
  simp only [dispGenerator, creation, annihilation]
  rcases m with - | m
  · simp
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    ring

lemma dispGenerator_succ (α : ℂ) (m : ℕ) :
    dispGenerator α m (m + 1) = -(star α * ((√(m + 1) : ℝ) : ℂ)) := by
  simp [dispGenerator, creation, annihilation, show m + 1 + 1 ≠ m by omega]

/-- A row of the generator times a vector. -/
lemma tsum_dispGenerator_mul (α : ℂ) (m : ℕ) (f : ℕ → ℂ) :
    ∑' l, dispGenerator α m l * f l =
      α * ((√m : ℝ) : ℂ) * f (m - 1) - star α * ((√(m + 1) : ℝ) : ℂ) * f (m + 1) := by
  rw [tsum_eq_sum (s := {m - 1, m + 1}) (fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [dispGenerator_eq_zero α hl.1 hl.2, zero_mul]),
    Finset.sum_pair (by omega), dispGenerator_pred, dispGenerator_succ]
  ring

/-- The powers of the generator by the recursion `A^(k+1) = A A^k`. -/
lemma dispGeneratorPow_succ (α : ℂ) (k m n : ℕ) :
    dispGeneratorPow α (k + 1) m n =
      α * ((√m : ℝ) : ℂ) * dispGeneratorPow α k (m - 1) n -
        star α * ((√(m + 1) : ℝ) : ℂ) * dispGeneratorPow α k (m + 1) n := by
  rw [dispGeneratorPow, tsum_dispGenerator_mul]

/-- The row `m` of `A^k` vanishes beyond `m + k`. -/
lemma dispGeneratorPow_eq_zero (α : ℂ) (k : ℕ) :
    ∀ {m l : ℕ}, m + k < l → dispGeneratorPow α k m l = 0 := by
  induction k with
  | zero =>
    intro m l h
    simp only [dispGeneratorPow]
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro m l h
    rw [dispGeneratorPow_succ, ih (by omega), ih (by omega)]
    ring

/-! ### `D(tα)` as an entire function of `t` -/

lemma hasDerivAt_powDiv_succ (x : ℂ) (m k : ℕ) (t : ℂ) :
    HasDerivAt (fun s => powDiv (s * x) (m + 1) k) (x * powDiv (t * x) m k) t := by
  by_cases h : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : k + d + 1 - k = d + 1 := by omega
    have e2 : k + d - k = d := by omega
    simp only [powDiv, ite_eq_left (show k ≤ k + d + 1 by omega), ite_eq_left h, e1, e2]
    have hd : HasDerivAt (fun s : ℂ => (s * x) ^ (d + 1) / ((d + 1)! : ℂ))
        (((d + 1 : ℕ) : ℂ) * (t * x) ^ (d + 1 - 1) * x / ((d + 1)! : ℂ)) t :=
      ((hasDerivAt_pow (d + 1) (t * x)).comp t (hasDerivAt_mul_const x)).div_const _
    refine hd.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have h1 : (d ! : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    have h2 : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast d.succ_ne_zero
    field_simp
  · rw [powDiv_of_lt _ (by omega), mul_zero]
    by_cases h' : k = m + 1
    · subst h'
      simp only [powDiv, le_refl, ite_true, Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact hasDerivAt_const t 1
    · have e : (fun s : ℂ => powDiv (s * x) (m + 1) k) = fun _ => 0 :=
        funext fun s => powDiv_of_lt _ (by omega)
      rw [e]
      exact hasDerivAt_const t 0

/-- The derivative of `powDiv (t x) m k` in `t`. -/
def dpow (x t : ℂ) (m k : ℕ) : ℂ := if m = 0 then 0 else x * powDiv (t * x) (m - 1) k

lemma hasDerivAt_powDiv (x : ℂ) (m k : ℕ) (t : ℂ) :
    HasDerivAt (fun s => powDiv (s * x) m k) (dpow x t m k) t := by
  rcases m with - | m
  · simp only [dpow, ite_true, powDiv, Nat.zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact hasDerivAt_const t _
  · simpa [dpow] using hasDerivAt_powDiv_succ x m k t

lemma hasDerivAt_redSum (x y : ℂ) (m n N : ℕ) (t : ℂ) :
    HasDerivAt (fun s => redSum (s * x) (s * y) m n N)
      ((if m = 0 then 0 else x * redSum (t * x) (t * y) (m - 1) n N) +
        (if n = 0 then 0 else y * redSum (t * x) (t * y) m (n - 1) N)) t := by
  unfold redSum
  have h := HasDerivAt.fun_sum (u := Finset.range N) fun k _ =>
    (((hasDerivAt_powDiv x m k t).mul (hasDerivAt_powDiv y n k t)).div_const (k ! : ℂ))
  convert h using 1
  simp only [add_div, Finset.sum_add_distrib, dpow]
  congr 1
  · split_ifs
    · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  · split_ifs
    · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

lemma sqrt_fact_succ_mul (m : ℕ) (c : ℝ) :
    √((m + 1)! * c) = √(m + 1) * √(m ! * c) := by
  rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  push_cast
  ring_nf

/-- `d/dt polyDisp (t x) (t y) m n`
`= x √m polyDisp (t x) (t y) (m-1) n + y √n polyDisp (t x) (t y) m (n-1)`. -/
lemma hasDerivAt_polyDisp (x y : ℂ) (m n : ℕ) (t : ℂ) :
    HasDerivAt (fun s => polyDisp (s * x) (s * y) m n)
      (x * ((√m : ℝ) : ℂ) * polyDisp (t * x) (t * y) (m - 1) n +
        y * ((√n : ℝ) : ℂ) * polyDisp (t * x) (t * y) m (n - 1)) t := by
  refine ((hasDerivAt_redSum x y m n (min m n + 1) t).const_mul
    ((√(m ! * n !) : ℝ) : ℂ)).congr_deriv ?_
  rw [mul_add]
  congr 1
  · rcases m with - | m
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, polyDisp,
        redSum_eq _ _ (show min m n < min (m + 1) n + 1 by omega), sqrt_fact_succ_mul m]
      push_cast
      ring
  · rcases n with - | n
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, polyDisp,
        redSum_eq _ _ (show min m n < min m (n + 1) + 1 by omega),
        show ((m ! : ℝ) * ((n + 1)! : ℝ)) = ((n + 1)! : ℝ) * (m ! : ℝ) by ring,
        sqrt_fact_succ_mul n, show ((n ! : ℝ) * (m ! : ℝ)) = (m ! : ℝ) * (n ! : ℝ) by ring]
      push_cast
      ring

/-- `⟨m|D(tα)|n⟩` as an entire function of `t`: in `displacement`, `α` becomes `tα` and `α*` becomes
`t α*`. -/
def dispEntire (α : ℂ) (m n : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (t ^ 2 * (α * -star α) / 2) * polyDisp (t * α) (t * -star α) m n

/-- `d/dt D(tα) = (α a† - α* a) D(tα)`. -/
lemma hasDerivAt_dispEntire (α : ℂ) (m n : ℕ) (t : ℂ) :
    HasDerivAt (dispEntire α m n)
      (α * ((√m : ℝ) : ℂ) * dispEntire α (m - 1) n t -
        star α * ((√(m + 1) : ℝ) : ℂ) * dispEntire α (m + 1) n t) t := by
  have he := (((hasDerivAt_pow 2 t).mul_const (α * -star α)).div_const 2).cexp
  refine (he.mul (hasDerivAt_polyDisp α (-star α) m n t)).congr_deriv ?_
  have hl := polyDisp_ladder (t * α) (t * -star α) m n
  simp only [dispEntire]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  linear_combination (star α * Complex.exp (t ^ 2 * (α * -star α) / 2)) * hl

lemma differentiable_dispEntire (α : ℂ) (m n : ℕ) : Differentiable ℂ (dispEntire α m n) :=
  fun t => (hasDerivAt_dispEntire α m n t).differentiableAt

lemma deriv_dispEntire (α : ℂ) (m n : ℕ) :
    deriv (dispEntire α m n) = fun t => α * ((√m : ℝ) : ℂ) * dispEntire α (m - 1) n t -
      star α * ((√(m + 1) : ℝ) : ℂ) * dispEntire α (m + 1) n t :=
  funext fun t => (hasDerivAt_dispEntire α m n t).deriv

lemma powDiv_zero (m k : ℕ) : powDiv 0 m k = if k = m then 1 else 0 := by
  unfold powDiv
  by_cases h : k = m
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h' : k ≤ m
    · rw [ite_eq_left h', zero_pow (by omega), zero_div]
    · rw [ite_eq_right h']

lemma dispEntire_zero (α : ℂ) (m n : ℕ) : dispEntire α m n 0 = if m = n then 1 else 0 := by
  simp only [dispEntire, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Complex.exp_zero, one_mul, polyDisp, redSum, powDiv_zero]
  by_cases h : m = n
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single m (fun k _ hk => by simp [hk])
      (fun hm => absurd (Finset.mem_range.2 (by omega)) hm), Real.sqrt_mul_self (by positivity)]
    have : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    simp only [ite_true, one_mul]
    push_cast
    field_simp
  · rw [ite_eq_right h, Finset.sum_eq_zero fun k _ => ?_, mul_zero]
    by_cases hk : k = m
    · subst hk
      simp [h]
    · simp [hk]

lemma dispEntire_one (α : ℂ) (m n : ℕ) : dispEntire α m n 1 = displacement α m n := by
  have h : α * star α = (‖α‖ : ℂ) ^ 2 := Complex.mul_conj' α
  rw [dispEntire, displacement_eq, one_pow, one_mul, one_mul, one_mul, mul_neg, h,
    Complex.ofReal_exp]
  push_cast
  ring_nf

/-! ### The Taylor series -/

lemma summable_dispGeneratorPow_mul (α : ℂ) (k m : ℕ) (g : ℕ → ℂ) :
    Summable fun l => dispGeneratorPow α k m l * g l :=
  summable_of_ne_finset_zero (s := Finset.range (m + k + 1)) fun l hl => by
    rw [Finset.mem_range, not_lt] at hl
    rw [dispGeneratorPow_eq_zero α k (by omega), zero_mul]

/-- The `k`-th derivative of `D(tα)` is `A^k D(tα)`. -/
lemma iteratedDeriv_dispEntire (α : ℂ) (k : ℕ) :
    ∀ m n t, iteratedDeriv k (dispEntire α m n) t =
      ∑' l, dispGeneratorPow α k m l * dispEntire α l n t := by
  induction k with
  | zero =>
    intro m n t
    simp only [iteratedDeriv_zero, dispGeneratorPow, ite_mul, one_mul, zero_mul]
    rw [tsum_eq_single m fun l hl => by rw [ite_eq_right (Ne.symm hl)], ite_eq_left rfl]
  | succ k ih =>
    intro m n t
    have hc : ∀ (c : ℂ) (j : ℕ), ContDiffAt ℂ k (fun t => c * dispEntire α j n t) t :=
      fun c j => ((differentiable_dispEntire α j n).const_mul c).contDiff.contDiffAt
    rw [iteratedDeriv_succ', deriv_dispEntire, iteratedDeriv_fun_sub (hc _ _) (hc _ _),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ih, ih,
      ← tsum_mul_left, ← tsum_mul_left,
      ← (summable_dispGeneratorPow_mul α k (m - 1) _).mul_left _ |>.tsum_sub
        ((summable_dispGeneratorPow_mul α k (m + 1) _).mul_left _)]
    refine tsum_congr fun l => ?_
    rw [dispGeneratorPow_succ]
    ring

lemma iteratedDeriv_dispEntire_zero (α : ℂ) (k m n : ℕ) :
    iteratedDeriv k (dispEntire α m n) 0 = dispGeneratorPow α k m n := by
  rw [iteratedDeriv_dispEntire]
  simp only [dispEntire_zero, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single n fun l hl => by rw [ite_eq_right hl], ite_eq_left rfl]

/-- **Item 3.** The displacement operator is `exp(α a† - α* a)`. -/
theorem displacementIsExp : DisplacementIsExp := by
  intro α m n
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_dispEntire α m n) 0 1
  rw [dispEntire_one] at h
  refine h.congr_fun fun k => ?_
  rw [iteratedDeriv_dispEntire_zero, sub_zero, one_pow, one_smul, smul_eq_mul, div_eq_inv_mul]

end F17
