module

public import F17.DefsMore

/-!
# F17, the squeezed vacua are unit vectors with infinite Fock support

`S(r)|0⟩` has the amplitudes `(cosh r)^{-1/2} (-tanh r)^p √((2p)!) / (2^p p!)` on the levels
`2p`. Its squared norm is `(cosh r)^{-1} ∑ binom(2p, p) (tanh² r / 4)^p`, and the binomial series
`∑ binom(2p, p) (x/4)^p = (1 - x)^{-1/2}` (`hasSum_centralBinom`, from Mathlib's binomial series
`one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`) with `1 - tanh² r = cosh^{-2} r` gives `1`
(`hasSum_norm_squeezedVacuum`). For `r ≠ 0` all even amplitudes are nonzero
(`squeezedVacuum_unbounded`).
-/

open scoped Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-! ### Hyperbolic functions -/

lemma one_sub_tanh_sq (r : ℝ) : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
  have hc := (Real.cosh_pos r).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
  field_simp
  ring

lemma tanh_sq_lt_one (r : ℝ) : Real.tanh r ^ 2 < 1 := by
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  exact ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩

lemma tanh_ne_zero {r : ℝ} (h : r ≠ 0) : Real.tanh r ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (Real.sinh_ne_zero.2 h) (Real.cosh_pos r).ne'

/-! ### The central binomial series -/

/-- `(1/2) (3/2) ⋯ (n - 1/2) = (2n)! / (4^n n!)`. -/
lemma ascPochhammer_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) = ((2 * n)! : ℝ) / (4 ^ n * n !) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have := n.factorial_ne_zero
    push_cast
    field_simp
    ring

/-- The coefficient of the binomial series: `binom(n - 1/2, n) = (2n)! / (4^n n!²)`. -/
lemma ringChoose_half (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + n - 1) n = ((2 * n)! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose ((1 / 2 : ℝ) + n - 1) n
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
    show (1 / 2 : ℝ) + n - 1 - n + 1 = 1 / 2 by ring, ascPochhammer_half, nsmul_eq_mul] at h
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  calc Ring.choose ((1 / 2 : ℝ) + n - 1) n
      = (n ! * Ring.choose ((1 / 2 : ℝ) + n - 1) n) / n ! := by field_simp
    _ = _ := by
      rw [← h]
      field_simp

/-- **The central binomial series** `∑ binom(2k, k) (x/4)^k = 1/√(1 - x)` for `0 ≤ x < 1`. -/
theorem hasSum_centralBinom {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => ((2 * k)! : ℝ) / (4 ^ k * (k ! : ℝ) ^ 2) * x ^ k) (√(1 - x))⁻¹ := by
  have hb := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum
    (y := x) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]
      exact ENNReal.ofReal_lt_one.2 h1)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, ringChoose_half, zero_add,
    smul_eq_mul] at hb
  rw [Real.sqrt_eq_rpow, ← one_div]
  exact hb

/-! ### The squeezed vacua -/

/-- **`S(r)|0⟩` is a unit vector.** -/
theorem hasSum_norm_squeezedVacuum (r : ℝ) : HasSum (fun n => ‖squeezedVacuum r n‖ ^ 2) 1 := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    simp only at h
    omega
  rw [← hinj.hasSum_iff fun n hn => ?_]
  · have hc := Real.cosh_pos r
    have hs := (hasSum_centralBinom (sq_nonneg (Real.tanh r)) (tanh_sq_lt_one r)).mul_left
      (Real.cosh r)⁻¹
    have hv : (Real.cosh r)⁻¹ * (√(1 - Real.tanh r ^ 2))⁻¹ = 1 := by
      rw [one_sub_tanh_sq, Real.sqrt_inv, Real.sqrt_sq hc.le, inv_inv, inv_mul_cancel₀ hc.ne']
    rw [hv] at hs
    refine hs.congr_fun fun k => ?_
    have he : Even (2 * k) := even_two_mul k
    simp only [Function.comp, squeezedVacuum, he, ite_true, Nat.mul_div_cancel_left k two_pos,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : 0 ≤ ((2 * k)! : ℝ) := Nat.cast_nonneg _
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.2 hc.le), Real.sq_sqrt h1, mul_pow,
      ← pow_mul, ← pow_mul, neg_pow]
    have h4 : (4 : ℝ) ^ k = 2 ^ (k * 2) := by rw [pow_mul']; norm_num
    have hm : (-1 : ℝ) ^ (k * 2) = 1 := by rw [pow_mul']; norm_num
    rw [h4, hm, pow_mul' (Real.tanh r) k 2]
    ring
  · have hne : ¬ Even n := fun ⟨k, hk⟩ => hn ⟨k, by simp only; omega⟩
    simp [squeezedVacuum, hne]

/-- **For `r ≠ 0`, `S(r)|0⟩` is not Fock-bounded**: its amplitude on every even level is nonzero. -/
theorem squeezedVacuum_unbounded {r : ℝ} (hr : r ≠ 0) (N : ℕ) :
    ∃ n, N < n ∧ squeezedVacuum r n ≠ 0 := by
  refine ⟨2 * N + 2, by omega, ?_⟩
  have he : Even (2 * N + 2) := ⟨N + 1, by ring⟩
  have hc := Real.cosh_pos r
  rw [squeezedVacuum, ite_eq_left he, Complex.ofReal_ne_zero]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact (Real.sqrt_pos.2 (inv_pos.2 hc)).ne'
  · exact pow_ne_zero _ (neg_ne_zero.2 (tanh_ne_zero hr))
  · exact (Real.sqrt_pos.2 (by exact_mod_cast (2 * N + 2).factorial_pos)).ne'
  · exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast Nat.factorial_ne_zero _)

end F17
