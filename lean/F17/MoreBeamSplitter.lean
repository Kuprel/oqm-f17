module

public import F17.DefsMore

/-!
# F17, the beam splitter is `exp(π/4 (a† b - a b†))`

The generator `G = a† b - a b†` keeps the total photon number `N`. On the states `|i, N - i⟩`,
`G |l, N - l⟩ = √((l + 1)(N - l)) |l + 1, N - l - 1⟩ - √(l (N - l + 1)) |l - 1, N - l + 1⟩`
(`genMat`, and `bsBlock_eq`). For a real `t` let `rotMat N t` be the matrix with elements
`√(i! (N - i)! / (l! (N - l)!))` times the coefficient of `X^i` in
`(X cos t - sin t)^l (X sin t + cos t)^(N - l)`, the closed form of `exp(t G)` on the block.
Then `rotMat N 0 = 1` and `d/dt rotMat N t = rotMat N t * G` (`hasDerivAt_rotMat`): the derivative
is taken coefficientwise in the polynomials. Hence `rotMat N t * exp(-t G)` has derivative zero, is
constant, and `rotMat N t = exp(t G)` (`rotMat_eq_exp`). At `t = π/4` the closed form is
`beamSplitter` (`rotEntry_pi_div_four`), at `t = -π/4` it is `beamSplitterNeg`.
-/

open scoped Nat
open Polynomial NormedSpace

@[expose] public noncomputable section

namespace F17

/-! ### Derivatives of polynomials, coefficientwise -/

/-- The coefficients of the polynomials `f s` have the derivatives `f'.coeff i` at `t`. -/
def HasCoeffDerivAt (f : ℝ → ℝ[X]) (f' : ℝ[X]) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => (f s).coeff i) (f'.coeff i) t

lemma HasCoeffDerivAt.congr {f : ℝ → ℝ[X]} {f' g' : ℝ[X]} {t : ℝ} (h : HasCoeffDerivAt f f' t)
    (e : f' = g') : HasCoeffDerivAt f g' t := e ▸ h

/-- The product rule. -/
lemma HasCoeffDerivAt.mul {f g : ℝ → ℝ[X]} {f' g' : ℝ[X]} {t : ℝ}
    (hf : HasCoeffDerivAt f f' t) (hg : HasCoeffDerivAt g g' t) :
    HasCoeffDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  intro i
  simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ => (hf x.1).mul (hg x.2)

lemma hasCoeffDerivAt_const (p : ℝ[X]) (t : ℝ) : HasCoeffDerivAt (fun _ => p) 0 t :=
  fun i => by simpa using hasDerivAt_const t (p.coeff i)

/-- The power rule. -/
lemma HasCoeffDerivAt.pow {f : ℝ → ℝ[X]} {f' : ℝ[X]} {t : ℝ} (hf : HasCoeffDerivAt f f' t) :
    ∀ n : ℕ, HasCoeffDerivAt (fun s => f s ^ n) (C (n : ℝ) * f t ^ (n - 1) * f') t
  | 0 => by simpa using hasCoeffDerivAt_const 1 t
  | n + 1 => by
    have h := (hf.pow n).mul hf
    simp only [← pow_succ] at h
    refine h.congr ?_
    rcases n with - | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-- Polynomials of degree one. -/
lemma hasCoeffDerivAt_linear {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasCoeffDerivAt (fun s => C (a s) * X + C (b s)) (C a' * X + C b') t := by
  intro i
  simp only [coeff_add, coeff_C_mul_X, coeff_C]
  rcases i with - | - | i
  · simpa using hb
  · simpa using ha
  · simpa using hasDerivAt_const t (0 : ℝ)

/-! ### The closed form of `exp(t (a† b - a b†))` on a block -/

/-- `X cos t - sin t`. -/
def rotU (t : ℝ) : ℝ[X] := C (Real.cos t) * X + C (-Real.sin t)

/-- `X sin t + cos t`. -/
def rotW (t : ℝ) : ℝ[X] := C (Real.sin t) * X + C (Real.cos t)

lemma hasCoeffDerivAt_rotU (t : ℝ) : HasCoeffDerivAt rotU (-rotW t) t := by
  refine (hasCoeffDerivAt_linear (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg).congr ?_
  rw [rotW, map_neg, map_neg]
  ring

lemma hasCoeffDerivAt_rotW (t : ℝ) : HasCoeffDerivAt rotW (rotU t) t :=
  hasCoeffDerivAt_linear (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t)

/-- `d/dt (U^l W^d) = d U^(l+1) W^(d-1) - l U^(l-1) W^(d+1)`, as `U' = -W` and `W' = U`. -/
lemma hasCoeffDerivAt_rotPow (l d : ℕ) (t : ℝ) :
    HasCoeffDerivAt (fun s => rotU s ^ l * rotW s ^ d)
      (C (d : ℝ) * (rotU t ^ (l + 1) * rotW t ^ (d - 1)) -
        C (l : ℝ) * (rotU t ^ (l - 1) * rotW t ^ (d + 1))) t := by
  refine (((hasCoeffDerivAt_rotU t).pow l).mul ((hasCoeffDerivAt_rotW t).pow d)).congr ?_
  ring

/-- The normalization `√(i! (N - i)! / (l! (N - l)!))`. -/
def rotScale (N i l : ℕ) : ℝ := √(i ! * (N - i)! / (l ! * (N - l)!))

/-- `⟨i, N - i| exp(t (a† b - a b†)) |l, N - l⟩`, in closed form. -/
def rotEntry (N : ℕ) (t : ℝ) (i l : ℕ) : ℝ :=
  rotScale N i l * (rotU t ^ l * rotW t ^ (N - l)).coeff i

/-- The closed form of `exp(t (a† b - a b†))` on the block of total photon number `N`. -/
def rotMat (N : ℕ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i l => rotEntry N t i l

/-- The block of the generator `a† b - a b†`, with real entries. -/
def genEntry (N k l : ℕ) : ℝ :=
  (if k = l + 1 then √(k : ℝ) * √((N - l : ℕ) : ℝ) else 0) -
    (if k + 1 = l then √(l : ℝ) * √((N - k : ℕ) : ℝ) else 0)

/-- The block of the generator `a† b - a b†` as a real matrix. -/
def genMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k l => genEntry N k l

/-- `bsBlock N` is `genMat N` with complex entries. -/
lemma bsBlock_eq (N : ℕ) : bsBlock N = (genMat N).map (fun x : ℝ => (x : ℂ)) := by
  ext k l
  have hk := k.isLt
  have hl := l.isLt
  simp only [bsBlock, genMat, genEntry, bsGenerator, creation, annihilation, Matrix.of_apply,
    Matrix.map_apply]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

/-- The generator keeps the total photon number. -/
theorem bsGenerator_eq_zero {j k m n : ℕ} (h : m + n ≠ j + k) : bsGenerator j k m n = 0 := by
  simp only [bsGenerator, creation, annihilation]
  split_ifs <;> first | (exfalso; omega) | simp

/-! ### The derivative of the closed form -/

/-- Multiplying by the block of the generator. -/
lemma sum_mul_genEntry (N : ℕ) (f : ℕ → ℝ) {l : ℕ} (hl : l ≤ N) :
    ∑ k ∈ Finset.range (N + 1), f k * genEntry N k l =
      (if l + 1 ≤ N then f (l + 1) * (√((l + 1 : ℕ) : ℝ) * √((N - l : ℕ) : ℝ)) else 0) -
      (if 1 ≤ l then f (l - 1) * (√(l : ℝ) * √((N - (l - 1) : ℕ) : ℝ)) else 0) := by
  simp only [genEntry, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    by_cases h : l + 1 ≤ N
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · rcases l with - | l
    · simp
    · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range,
        Nat.add_sub_cancel]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]

lemma sqrt_three_mul {a b : ℝ} (c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a * (√b * √c) = √(a * b * c) := by
  rw [← Real.sqrt_mul hb, ← Real.sqrt_mul ha, mul_assoc]

lemma sqrt_mul_self_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * y = √(x * y ^ 2) := by
  rw [Real.sqrt_mul hx, Real.sqrt_sq hy]

/-- Raising the first index of the normalization. -/
lemma scale_up {c : ℝ} (hc : 0 ≤ c) (p q : ℕ) :
    √(c / ((p + 1)! * q !)) * (√((p + 1 : ℕ) : ℝ) * √((q + 1 : ℕ) : ℝ)) =
      √(c / (p ! * (q + 1)!)) * ((q + 1 : ℕ) : ℝ) := by
  rw [sqrt_three_mul _ (div_nonneg hc (by positivity)) (by positivity),
    sqrt_mul_self_eq (div_nonneg hc (by positivity)) (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- Lowering the first index of the normalization. -/
lemma scale_down {c : ℝ} (hc : 0 ≤ c) (p q : ℕ) :
    √(c / (p ! * (q + 1)!)) * (√((p + 1 : ℕ) : ℝ) * √((q + 1 : ℕ) : ℝ)) =
      √(c / ((p + 1)! * q !)) * ((p + 1 : ℕ) : ℝ) := by
  rw [sqrt_three_mul _ (div_nonneg hc (by positivity)) (by positivity),
    sqrt_mul_self_eq (div_nonneg hc (by positivity)) (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- The entries of `rotMat N t * genMat N`. -/
lemma rotMat_mul_genMat (N : ℕ) (t : ℝ) (i l : Fin (N + 1)) :
    (rotMat N t * genMat N) i l = rotScale N i l *
      (C ((N - l : ℕ) : ℝ) * (rotU t ^ ((l : ℕ) + 1) * rotW t ^ (N - l - 1)) -
        C ((l : ℕ) : ℝ) * (rotU t ^ ((l : ℕ) - 1) * rotW t ^ (N - l + 1))).coeff i := by
  have hl := l.isLt
  rw [Matrix.mul_apply]
  simp only [rotMat, genMat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => rotEntry N t i k * genEntry N k l) (N + 1),
    sum_mul_genEntry N _ (by omega), coeff_sub, coeff_C_mul, coeff_C_mul, mul_sub]
  have hc : (0 : ℝ) ≤ (i : ℕ)! * (N - i)! := by positivity
  congr 1
  · by_cases h : (l : ℕ) + 1 ≤ N
    · rw [ite_eq_left h, rotEntry, mul_right_comm, rotScale, rotScale]
      obtain ⟨q, hq⟩ : ∃ q, N - l = q + 1 := ⟨N - l - 1, by omega⟩
      rw [show N - ((l : ℕ) + 1) = q by omega, show N - (l : ℕ) - 1 = q by omega, hq,
        scale_up hc]
      ring
    · rw [ite_eq_right h, show N - (l : ℕ) = 0 by omega]
      simp
  · by_cases h : 1 ≤ (l : ℕ)
    · rw [ite_eq_left h, rotEntry, mul_right_comm, rotScale, rotScale]
      obtain ⟨p, hp⟩ : ∃ p, (l : ℕ) = p + 1 := ⟨l - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, N - l = q := ⟨N - l, rfl⟩
      rw [hp, Nat.add_sub_cancel, show N - p = q + 1 by omega, show N - (p + 1) = q by omega,
        scale_down hc]
      ring
    · rw [ite_eq_right h, show (l : ℕ) = 0 by omega]
      simp

/-- `d/dt rotMat N t = rotMat N t * G`. -/
lemma hasDerivAt_rotMat (N : ℕ) (t : ℝ) (i l : Fin (N + 1)) :
    HasDerivAt (fun s => rotMat N s i l) ((rotMat N t * genMat N) i l) t := by
  rw [rotMat_mul_genMat]
  have h := (hasCoeffDerivAt_rotPow l (N - l) t i).const_mul (rotScale N i l)
  simpa only [rotMat, Matrix.of_apply, rotEntry] using h

/-- `rotMat N 0 = 1`. -/
lemma rotMat_zero (N : ℕ) : rotMat N 0 = 1 := by
  ext i l
  simp only [rotMat, Matrix.of_apply, rotEntry, rotU, rotW, Real.cos_zero, Real.sin_zero,
    neg_zero, map_one, map_zero, one_mul, zero_mul, zero_add, add_zero, one_pow, mul_one,
    coeff_X_pow, Matrix.one_apply, Fin.ext_iff]
  by_cases h : (i : ℕ) = l
  · simp only [h, ite_true, mul_one, rotScale]
    rw [div_self (by positivity), Real.sqrt_one]
  · simp only [h, ite_false, mul_zero]

/-! ### The closed form is the matrix exponential -/

/-- The entries of `exp(u A)` are differentiable in `u`, with derivative the entries of
`A exp(u A)`. -/
lemma hasDerivAt_exp_entry {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (t : ℝ)
    (k l : Fin (N + 1)) :
    HasDerivAt (fun u : ℝ => exp (u • A) k l) ((A * exp (t • A)) k l) t := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ k l)
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- **The closed form is `exp(t (a† b - a b†))`** on the block of total photon number `N`. -/
theorem rotMat_eq_exp (N : ℕ) (t : ℝ) : rotMat N t = exp (t • genMat N) := by
  set G := genMat N
  have hF : ∀ s : ℝ, ∀ i l, HasDerivAt (fun u => (rotMat N u * exp (u • -G)) i l) 0 s := by
    intro s i l
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_rotMat N s i k).mul (hasDerivAt_exp_entry (-G) s k l)
    simp only [Matrix.mul_apply]
    convert h using 1
    rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.add_apply,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel, Matrix.zero_apply]
  have h1 : rotMat N t * exp (t • -G) = 1 := by
    ext i l
    rw [is_const_of_deriv_eq_zero (fun s => (hF s i l).differentiableAt)
      (fun s => (hF s i l).deriv) t 0, rotMat_zero, zero_smul, exp_zero, Matrix.mul_one]
  have h2 : exp (t • -G) * exp (t • G) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl G).neg_left.smul_left t).smul_right t),
      smul_neg, neg_add_cancel, exp_zero]
  calc rotMat N t = rotMat N t * (exp (t • -G) * exp (t • G)) := by rw [h2, Matrix.mul_one]
    _ = exp (t • G) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The matrix exponential of the complex block of the generator. -/
theorem exp_bsBlock (N : ℕ) (t : ℝ) (i l : Fin (N + 1)) :
    exp ((t : ℂ) • bsBlock N) i l = (rotEntry N t i l : ℂ) := by
  have hm : (t : ℂ) • bsBlock N = Complex.ofRealHom.mapMatrix (t • genMat N) := by
    ext k l
    simp [bsBlock_eq]
  have hc : Continuous (Complex.ofRealHom.mapMatrix (m := Fin (N + 1))) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have he : exp (Complex.ofRealHom.mapMatrix (t • genMat N)) =
      Complex.ofRealHom.mapMatrix (exp (t • genMat N)) := by
    open scoped Matrix.Norms.Operator in exact (map_exp _ hc _).symm
  rw [hm, he, ← rotMat_eq_exp]
  rfl

/-! ### The balanced beam splitters `exp(± π/4 (a† b - a b†))` -/

lemma sqrt_two_div_two_pow (N : ℕ) : (√2 / 2 : ℝ) ^ N = 1 / √2 ^ N := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : (√2 / 2 : ℝ) = (√2)⁻¹ := by
    rw [inv_eq_one_div, div_eq_div_iff two_ne_zero (by positivity), h2, one_mul]
  rw [h, inv_pow, one_div]

lemma C_pow_mul_C_pow {a : ℝ} {N l : ℕ} (hl : l ≤ N) :
    (C a : ℝ[X]) ^ l * C a ^ (N - l) = C (a ^ N) := by
  rw [← pow_add, Nat.add_sub_cancel' hl, map_pow]

lemma rotPow_pi_div_four {N l : ℕ} (hl : l ≤ N) :
    rotU (Real.pi / 4) ^ l * rotW (Real.pi / 4) ^ (N - l) =
      C ((√2 / 2) ^ N) * ((X - 1) ^ l * (X + 1) ^ (N - l)) := by
  have hu : rotU (Real.pi / 4) = C (√2 / 2) * (X - 1) := by
    rw [rotU, Real.cos_pi_div_four, Real.sin_pi_div_four, map_neg]; ring
  have hw : rotW (Real.pi / 4) = C (√2 / 2) * (X + 1) := by
    rw [rotW, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [hu, hw, mul_pow, mul_pow, ← C_pow_mul_C_pow hl]
  ring

lemma rotPow_neg_pi_div_four {N l : ℕ} (hl : l ≤ N) :
    rotU (-(Real.pi / 4)) ^ l * rotW (-(Real.pi / 4)) ^ (N - l) =
      C ((√2 / 2) ^ N) * ((X + 1) ^ l * (1 - X) ^ (N - l)) := by
  have hu : rotU (-(Real.pi / 4)) = C (√2 / 2) * (X + 1) := by
    rw [rotU, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, neg_neg]
    ring
  have hw : rotW (-(Real.pi / 4)) = C (√2 / 2) * (1 - X) := by
    rw [rotW, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, map_neg]
    ring
  rw [hu, hw, mul_pow, mul_pow, ← C_pow_mul_C_pow hl]
  ring

/-- At `t = π/4` the closed form is `beamSplitter`. -/
theorem rotEntry_pi_div_four {N i l : ℕ} (hi : i ≤ N) (hl : l ≤ N) :
    (rotEntry N (Real.pi / 4) i l : ℂ) = beamSplitter l (N - l) i (N - i) := by
  rw [rotEntry, rotPow_pi_div_four hl, coeff_C_mul, beamSplitter, ite_eq_left (by omega),
    show l + (N - l) = N by omega, sqrt_two_div_two_pow, rotScale]
  congr 1
  ring

/-- At `t = -π/4` the closed form is `beamSplitterNeg`. -/
theorem rotEntry_neg_pi_div_four {N i l : ℕ} (hi : i ≤ N) (hl : l ≤ N) :
    (rotEntry N (-(Real.pi / 4)) i l : ℂ) = beamSplitterNeg l (N - l) i (N - i) := by
  rw [rotEntry, rotPow_neg_pi_div_four hl, coeff_C_mul, beamSplitterNeg, ite_eq_left (by omega),
    show l + (N - l) = N by omega, sqrt_two_div_two_pow, rotScale]
  congr 1
  ring

/-! ### The opposite sign is the parity of the second mode -/

lemma coeff_comp_neg_X (p : ℝ[X]) (m : ℕ) : (p.comp (-X)).coeff m = (-1) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have h : ((monomial n a).comp (-X) : ℝ[X]) = C (a * (-1) ^ n) * X ^ n := by
      rw [monomial_comp, neg_pow, map_mul, map_pow, map_neg, map_one]
      ring
    rw [h, coeff_C_mul_X_pow, coeff_monomial, Finsupp.single_apply]
    by_cases hm : m = n
    · subst hm
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · simp [hm]

lemma coeff_neg_poly (j k m : ℕ) :
    ((X + 1) ^ j * (1 - X) ^ k : ℝ[X]).coeff m =
      (-1) ^ (j + m) * ((X - 1) ^ j * (X + 1) ^ k : ℝ[X]).coeff m := by
  have h1 : ((-1 : ℝ[X]) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have h : ((X + 1) ^ j * (1 - X) ^ k : ℝ[X]) =
      C ((-1 : ℝ) ^ j) * ((X - 1) ^ j * (X + 1) ^ k : ℝ[X]).comp (-X) := by
    rw [mul_comp, pow_comp, pow_comp, sub_comp, add_comp, X_comp, one_comp,
      show (-X - 1 : ℝ[X]) = -(X + 1) by ring, show (-X + 1 : ℝ[X]) = 1 - X by ring,
      neg_pow (X + 1 : ℝ[X]), map_pow, map_neg, map_one]
    linear_combination (-(X + 1) ^ j * (1 - X) ^ k : ℝ[X]) * h1
  rw [h, coeff_C_mul, coeff_comp_neg_X, pow_add]
  ring

/-- `U₋ = (-1)^{b†b} U (-1)^{b†b}`: the opposite sign is the parity of the second mode. -/
theorem beamSplitterNeg_eq (j k m n : ℕ) :
    beamSplitterNeg j k m n = (-1) ^ (k + n) * beamSplitter j k m n := by
  unfold beamSplitterNeg beamSplitter
  split_ifs with h
  · have hs : ((-1 : ℝ) ^ (j + m)) = (-1) ^ (k + n) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k + n),
        show (j + m) % 2 = (k + n) % 2 by omega]
    rw [coeff_neg_poly, hs]
    push_cast
    ring
  · simp

/-- **Item 1.** The beam splitter is `exp(π/4 (a† b - a b†))`. -/
theorem beamSplitterIsExp : BeamSplitterIsExp :=
  ⟨fun _ _ _ _ h => bsGenerator_eq_zero h, fun N i l => by
    rw [exp_bsBlock, rotEntry_pi_div_four (by omega) (by omega)]⟩

/-- The opposite sign is `exp(-π/4 (a† b - a b†))`. -/
theorem exp_neg_bsBlock (N : ℕ) (i l : Fin (N + 1)) :
    NormedSpace.exp (((-(Real.pi / 4) : ℝ) : ℂ) • bsBlock N) i l =
      beamSplitterNeg (l : ℕ) (N - l) (i : ℕ) (N - i) := by
  rw [exp_bsBlock, rotEntry_neg_pi_div_four (by omega) (by omega)]

end F17
