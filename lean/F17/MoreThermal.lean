module

public import F17.MoreSqueezedOutput
public import F17.CheckWigner

/-!
# F17, diagonal states and the Wigner function of a thermal state

A diagonal matrix with nonnegative entries summing to `1` is a state (`isState_diag`), and its
Wigner function is `(2/π) ∑ q_m ⟨m| D(2α) |m⟩ (-1)^m` (`wigner_diag`), with
`⟨m| D(β) |m⟩ = e^{-|β|²/2} L_m(|β|²)` (`displacement_diag`). The generating function of the
Laguerre polynomials `∑ z^m L_m(x) = e^{-xz/(1-z)} / (1 - z)` for `|z| < 1` (`hasSum_laguerre`) is
proved by summing `binom(i + d, d) (-x)^i / i! z^{i+d}` over `ℕ × ℕ` in two ways. For the thermal
weights `(1 - s) s^m` it gives the Gaussian
`W(α) = (2/π) (1 - s)/(1 + s) e^{-|2α|²/2} e^{s |2α|² / (1 + s)}` (`hasSum_thermal`).
-/

open scoped Nat ComplexOrder

@[expose] public noncomputable section

namespace F17

/-- The diagonal matrix `∑ q_m |m⟩⟨m|`. -/
def diagState (q : ℕ → ℝ) (m n : ℕ) : ℂ := if m = n then (q m : ℂ) else 0

/-- A diagonal matrix with nonnegative entries of sum `1` is a state. -/
theorem isState_diag {q : ℕ → ℝ} (hq : ∀ m, 0 ≤ q m) (h1 : HasSum q 1) :
    IsState (diagState q) := by
  refine ⟨fun v => Finset.sum_nonneg fun m hm => ?_, ?_⟩
  · rw [Finset.sum_eq_single m (fun n _ hn => by
      rw [diagState, ite_eq_right (Ne.symm hn), mul_zero, zero_mul]) (fun h => absurd hm h),
      diagState, ite_eq_left rfl]
    have e : star (v m) * (q m : ℂ) * v m = ((q m * Complex.normSq (v m) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [e]
    exact Complex.zero_le_real.2 (mul_nonneg (hq m) (Complex.normSq_nonneg _))
  · have h := Complex.hasSum_ofReal.2 h1
    rw [Complex.ofReal_one] at h
    refine h.congr_fun fun n => ?_
    rw [diagState, ite_eq_left rfl]

/-- The Wigner function of a diagonal matrix. -/
theorem wigner_diag (q : ℕ → ℝ) (α : ℂ) : wigner (diagState q) α =
    2 / Real.pi * ∑' m, (q m : ℂ) * (displacement (2 * α) m m * (-1) ^ m) := by
  unfold wigner
  congr 1
  refine tsum_congr fun m => ?_
  rw [tsum_eq_single m fun n hn => by rw [diagState, ite_eq_right (Ne.symm hn), zero_mul],
    diagState, ite_eq_left rfl]

/-- `⟨m| D(β) |m⟩ = e^{-|β|²/2} L_m(|β|²)`. -/
lemma displacement_diag (β : ℂ) (m : ℕ) :
    displacement β m m = ((Real.exp (-‖β‖ ^ 2 / 2) * laguerre m 0 (‖β‖ ^ 2) : ℝ) : ℂ) := by
  have h := displacement_laguerre β m 0
  have hm : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  simp only [add_zero, pow_zero, mul_one, div_self hm, Real.sqrt_one, Complex.ofReal_one,
    one_mul] at h
  rw [h]
  push_cast
  ring

/-! ### The generating function of the Laguerre polynomials -/

/-- The terms `binom(i + d, d) (-x)^i / i! z^{i+d}`, whose sum over `i + d = m` is
`z^m L_m(x)`. -/
def lagTerm (x z : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.1 + p.2).choose p.2 : ℝ) * ((-x) ^ p.1 / p.1 !) * z ^ (p.1 + p.2)

lemma choose_comm (i d : ℕ) : (i + d).choose d = (d + i).choose i := by
  rw [add_comm d i, Nat.choose_symm_add]

lemma hasSum_lagTerm_fiber (x : ℝ) {z : ℝ} (hz : |z| < 1) (i : ℕ) :
    HasSum (fun d => lagTerm x z (i, d)) (1 / (1 - z) * ((-x * z / (1 - z)) ^ i / i !)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one i (r := z)
    (by rwa [Real.norm_eq_abs])).mul_left ((-x) ^ i / i ! * z ^ i)
  have hz1 : 1 - z ≠ 0 := by
    have := (abs_lt.1 hz).2
    linarith
  convert h using 1
  · funext d
    simp only [lagTerm]
    rw [choose_comm, pow_add]
    ring
  · rw [div_pow, mul_pow, pow_succ]
    field_simp

lemma summable_lagTerm (x : ℝ) {z : ℝ} (hz : |z| < 1) : Summable (lagTerm x z) := by
  have hz0 : |(|z|)| < 1 := by rwa [abs_abs]
  have hfib := hasSum_lagTerm_fiber (|x|) hz0
  refine Summable.of_norm ?_
  have e : (fun p => ‖lagTerm x z p‖) = fun p => lagTerm (-|x|) (|z|) p := by
    funext p
    simp only [lagTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_neg,
      neg_neg]
  rw [e]
  refine (summable_prod_of_nonneg (fun p => ?_)).2 ⟨fun i => ?_, ?_⟩
  · simp only [Pi.zero_apply, lagTerm, neg_neg]
    positivity
  · exact (hasSum_lagTerm_fiber (-|x|) hz0 i).summable
  · simp_rw [fun i => (hasSum_lagTerm_fiber (-|x|) hz0 i).tsum_eq]
    exact (Real.summable_pow_div_factorial _).mul_left _

lemma sum_lagTerm_antidiagonal (x z : ℝ) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, lagTerm x z p = z ^ m * laguerre m 0 x := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, laguerre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [lagTerm, add_zero]
  rw [Nat.add_sub_cancel' (by omega : k ≤ m), neg_pow]
  ring

/-- **The generating function of the Laguerre polynomials**:
`∑ z^m L_m(x) = e^{-xz/(1-z)} / (1 - z)` for `|z| < 1`. -/
theorem hasSum_laguerre (x : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m => z ^ m * laguerre m 0 x) (1 / (1 - z) * Real.exp (-x * z / (1 - z))) := by
  have hs := summable_lagTerm x hz
  have he : HasSum (fun i => 1 / (1 - z) * ((-x * z / (1 - z)) ^ i / i !))
      (1 / (1 - z) * Real.exp (-x * z / (1 - z))) := by
    have := NormedSpace.expSeries_div_hasSum_exp (-x * z / (1 - z))
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have hv : HasSum (lagTerm x z) (1 / (1 - z) * Real.exp (-x * z / (1 - z))) := by
    have h2 := hs.hasSum.prod_fiberwise (hasSum_lagTerm_fiber x hz)
    rw [← h2.unique he]
    exact hs.hasSum
  have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hv).sigma
    (fun n => hasSum_fintype _)
  refine h3.congr_fun fun m => ?_
  rw [← sum_lagTerm_antidiagonal, ← Finset.sum_coe_sort]
  rfl

/-! ### The thermal states -/

lemma hasSum_thermal_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : HasSum (thermal s) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - s)
  rw [mul_inv_cancel₀ (by linarith)] at h
  exact h

lemma thermal_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (m : ℕ) : 0 ≤ thermal s m :=
  mul_nonneg (by linarith) (pow_nonneg h0 m)

/-- **The Wigner series of a thermal state**: with `u = |2α|²`,
`∑ (1 - s) s^m e^{-u/2} L_m(u) (-1)^m = (1 - s)/(1 + s) e^{-u/2} e^{su/(1+s)}`. -/
theorem hasSum_thermal {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (u : ℝ) :
    HasSum (fun m => thermal s m * (Real.exp (-u / 2) * laguerre m 0 u) * (-1) ^ m)
      ((1 - s) / (1 + s) * Real.exp (-u / 2) * Real.exp (u * s / (1 + s))) := by
  have hz : |-s| < 1 := by rwa [abs_neg, abs_of_nonneg h0]
  have h := (hasSum_laguerre u hz).mul_left ((1 - s) * Real.exp (-u / 2))
  convert h using 1
  · funext m
    rw [thermal, neg_pow s m]
    ring_nf
  · rw [sub_neg_eq_add, show -u * -s = u * s by ring]
    field_simp

end F17
