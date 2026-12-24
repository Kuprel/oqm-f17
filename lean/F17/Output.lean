module

public import F17.Defs

/-!
# F17: the beam-splitter state of the family

For the inputs `(|0⟩ ± a|2⟩)/√(1+a²)` the output amplitudes, times `1 + a²`, are `1` at `(0,0)`,
`-√2 a` at `(1,1)`, `a²/2` at `(2,2)`, `-(√6/4) a²` at `(4,0)` and `(0,4)`, and `0` elsewhere
(`outputAmplitude_family`). So the beam-splitter state is supported on the Fock levels `0, 1, 2, 4`,
and its only off-diagonal elements are those between the levels `0` and `4`
(`beamSplitterState_family`). Matrices of this shape are written `blockMat p₀ p₁ p₂ p₄ y`; all the
states of the proof have this form.
-/

open scoped ComplexOrder Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-! ### Matrices supported on the Fock levels 0, 1, 2, 4 -/

/-- The matrix `p₀|0⟩⟨0| + p₁|1⟩⟨1| + p₂|2⟩⟨2| + p₄|4⟩⟨4| + √6 y (|0⟩⟨4| + |4⟩⟨0|)`. -/
def blockMat (p₀ p₁ p₂ p₄ y : ℝ) (m n : ℕ) : ℂ :=
  match m, n with
  | 0, 0 => (p₀ : ℂ)
  | 1, 1 => (p₁ : ℂ)
  | 2, 2 => (p₂ : ℂ)
  | 4, 4 => (p₄ : ℂ)
  | 0, 4 => ((√6 * y : ℝ) : ℂ)
  | 4, 0 => ((√6 * y : ℝ) : ℂ)
  | _, _ => 0

/-- The Fock levels that occur in the proof. -/
def levels : Finset ℕ := {0, 1, 2, 4}

lemma sum_levels {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ levels, f m = f 0 + (f 1 + (f 2 + f 4)) := by
  simp [levels]

/-- `blockMat` vanishes on the rows outside the levels. -/
lemma blockMat_left (p₀ p₁ p₂ p₄ y : ℝ) {m : ℕ} (hm : m ∉ levels) (n : ℕ) :
    blockMat p₀ p₁ p₂ p₄ y m n = 0 := by
  simp only [levels, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨h0, h1, h2, h4⟩ := hm
  unfold blockMat
  split <;> simp_all

/-- `blockMat` vanishes on the columns outside the levels. -/
lemma blockMat_right (p₀ p₁ p₂ p₄ y : ℝ) (m : ℕ) {n : ℕ} (hn : n ∉ levels) :
    blockMat p₀ p₁ p₂ p₄ y m n = 0 := by
  simp only [levels, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨h0, h1, h2, h4⟩ := hn
  unfold blockMat
  split <;> simp_all

/-! ### The input vectors -/

lemma evenState_support (a : ℝ) : (evenState a).support ⊆ {0, 2} := by
  refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
  · exact Finsupp.support_single_subset.trans (by simp)
  · exact Finsupp.support_single_subset.trans (by simp)

lemma evenState_zero (a : ℝ) : evenState a 0 = ((1 / √(1 + a ^ 2) : ℝ) : ℂ) := by
  simp [evenState]

lemma evenState_two (a : ℝ) : evenState a 2 = ((a / √(1 + a ^ 2) : ℝ) : ℂ) := by
  simp [evenState]

/-- The input vectors are normalized. -/
theorem isFockBoundedPure_evenState (a : ℝ) : IsFockBoundedPure (evenState a) := by
  have hT : 0 < 1 + a ^ 2 := by positivity
  have hs : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt hT.le
  unfold IsFockBoundedPure
  rw [Finset.sum_subset (evenState_support a) (fun n _ hn => by
    rw [Finsupp.notMem_support_iff.1 hn]; simp), Finset.sum_pair (by norm_num),
    evenState_zero, evenState_two, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow, hs]
  field_simp

/-! ### The amplitudes after the beam splitter -/

lemma outputAmplitude_evenState (a b : ℝ) (m n : ℕ) :
    outputAmplitude (evenState a) (evenState b) m n =
      ((1 / √(1 + a ^ 2) * (1 / √(1 + b ^ 2)) : ℝ) : ℂ) *
        (beamSplitter 0 0 m n + b * beamSplitter 0 2 m n + a * beamSplitter 2 0 m n +
          a * b * beamSplitter 2 2 m n) := by
  unfold outputAmplitude
  have h1 : ∀ j, ∑ k ∈ (evenState b).support, evenState a j * evenState b k *
      beamSplitter j k m n = ∑ k ∈ ({0, 2} : Finset ℕ), evenState a j * evenState b k *
      beamSplitter j k m n := fun j =>
    Finset.sum_subset (evenState_support b) (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.1 hk]; simp)
  simp only [h1]
  rw [Finset.sum_subset (evenState_support a) (fun j _ hj => by
    rw [Finsupp.notMem_support_iff.1 hj]; simp), Finset.sum_pair (by norm_num),
    Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
    evenState_zero, evenState_two, evenState_zero, evenState_two]
  push_cast
  ring

lemma coeff_add_sq (m : ℕ) : ((X + 1) ^ 2 : ℝ[X]).coeff m =
    (if m = 2 then 1 else 0) + 2 * (if m = 1 then 1 else 0) + (if m = 0 then 1 else 0) := by
  have : ((X + 1) ^ 2 : ℝ[X]) = X ^ 2 + C 2 * X ^ 1 + 1 := by
    rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  rw [this, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_one]

lemma coeff_sub_sq (m : ℕ) : ((X - 1) ^ 2 : ℝ[X]).coeff m =
    (if m = 2 then 1 else 0) - 2 * (if m = 1 then 1 else 0) + (if m = 0 then 1 else 0) := by
  have : ((X - 1) ^ 2 : ℝ[X]) = X ^ 2 - C 2 * X ^ 1 + 1 := by
    rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  rw [this, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_one]

lemma coeff_sq_mul_sq (m : ℕ) : ((X - 1) ^ 2 * (X + 1) ^ 2 : ℝ[X]).coeff m =
    (if m = 4 then 1 else 0) - 2 * (if m = 2 then 1 else 0) + (if m = 0 then 1 else 0) := by
  have : ((X - 1) ^ 2 * (X + 1) ^ 2 : ℝ[X]) = X ^ 4 - C 2 * X ^ 2 + 1 := by
    rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
  rw [this, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_one]

/-- The output amplitudes of the family, times `1 + a²`. -/
def ampl (a : ℝ) (m n : ℕ) : ℝ :=
  match m, n with
  | 0, 0 => 1
  | 1, 1 => -(√2 * a)
  | 2, 2 => a ^ 2 / 2
  | 4, 0 => -(√6 / 4 * a ^ 2)
  | 0, 4 => -(√6 / 4 * a ^ 2)
  | _, _ => 0

lemma ampl_left (a : ℝ) {m : ℕ} (hm : m ∉ levels) (n : ℕ) : ampl a m n = 0 := by
  simp only [levels, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨h0, h1, h2, h4⟩ := hm
  unfold ampl
  split <;> simp_all

lemma ampl_right (a : ℝ) (m : ℕ) {n : ℕ} (hn : n ∉ levels) : ampl a m n = 0 := by
  simp only [levels, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨h0, h1, h2, h4⟩ := hn
  unfold ampl
  split <;> simp_all

lemma sqrt_two_inv : ((√2 : ℝ) : ℂ)⁻¹ = (√2 : ℝ) / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hi : (√2 : ℝ)⁻¹ = √2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  rw [← Complex.ofReal_inv, hi]
  push_cast
  rfl

lemma sqrt_twentyfour : (√24 : ℝ) = 2 * √6 := by
  rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma ampl_eq (a : ℝ) (m n : ℕ) :
    beamSplitter 0 0 m n + (-a : ℝ) * beamSplitter 0 2 m n + a * beamSplitter 2 0 m n +
      a * (-a : ℝ) * beamSplitter 2 2 m n = ampl a m n := by
  by_cases h : m ≤ 4 ∧ n ≤ 4
  · obtain ⟨hm, hn⟩ := h
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : (√2 : ℝ) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
    interval_cases m <;> interval_cases n <;>
      simp [beamSplitter, coeff_add_sq, coeff_sub_sq, coeff_sq_mul_sq, ampl, Nat.factorial, h2,
        h4, sqrt_twentyfour, sqrt_two_inv]
    all_goals ring
  · have h0 : m + n ≠ 0 + 0 := by omega
    have h2 : m + n ≠ 0 + 2 := by omega
    have h4 : m + n ≠ 2 + 2 := by omega
    have : ampl a m n = 0 := by
      unfold ampl
      split <;> simp_all
    simp only [beamSplitter, ite_eq_right h0, ite_eq_right h2, ite_eq_right h4, this]
    simp

/-- The amplitudes `⟨m, n|U|ψ_a ⊗ ψ_{-a}⟩` of the family. -/
theorem outputAmplitude_family (a : ℝ) (m n : ℕ) :
    outputAmplitude (evenState a) (evenState (-a)) m n =
      ((ampl a m n / (1 + a ^ 2) : ℝ) : ℂ) := by
  have hT : 0 < 1 + a ^ 2 := by positivity
  have hs : √(1 + a ^ 2) * √(1 + a ^ 2) = 1 + a ^ 2 := Real.mul_self_sqrt hT.le
  rw [outputAmplitude_evenState, ampl_eq, neg_sq, ← Complex.ofReal_mul]
  congr 1
  rw [div_mul_div_comm, hs]
  ring

/-! ### The beam-splitter state -/

/-- The beam-splitter state of `(|0⟩ + a|2⟩)/√(1+a²)` and `(|0⟩ - a|2⟩)/√(1+a²)`. -/
theorem beamSplitterState_family (a : ℝ) :
    beamSplitterState (evenState a) (evenState (-a)) =
      blockMat ((1 + 3 * a ^ 4 / 8) / (1 + a ^ 2) ^ 2) (2 * a ^ 2 / (1 + a ^ 2) ^ 2)
        (a ^ 4 / 4 / (1 + a ^ 2) ^ 2) (3 * a ^ 4 / 8 / (1 + a ^ 2) ^ 2)
        (-(a ^ 2 / 4) / (1 + a ^ 2) ^ 2) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6 : ((√6 : ℝ) : ℂ) ^ 2 = 6 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  funext m m'
  have hsum : beamSplitterState (evenState a) (evenState (-a)) m m' =
      ((∑ n ∈ levels, ampl a m n * ampl a m' n / (1 + a ^ 2) ^ 2 : ℝ) : ℂ) := by
    unfold beamSplitterState
    rw [tsum_eq_sum (s := levels) (fun n hn => by
      rw [outputAmplitude_family, ampl_right a m hn]; simp)]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [outputAmplitude_family, outputAmplitude_family, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    rw [div_mul_div_comm]
    ring
  rw [hsum]
  by_cases hm : m ∈ levels
  · by_cases hm' : m' ∈ levels
    · simp only [levels, Finset.mem_insert, Finset.mem_singleton] at hm hm'
      rcases hm with rfl | rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl | rfl <;>
        simp [levels, ampl, blockMat]
      · linear_combination ((a : ℂ) ^ 4 / 16 / (1 + (a : ℂ) ^ 2) ^ 2) * h6
      · ring
      · linear_combination ((a : ℂ) ^ 2 / (1 + (a : ℂ) ^ 2) ^ 2) * h2
      · ring
      · ring
      · linear_combination ((a : ℂ) ^ 4 / 16 / (1 + (a : ℂ) ^ 2) ^ 2) * h6
    · rw [blockMat_right _ _ _ _ _ m hm']
      simp [ampl_left a hm']
  · rw [blockMat_left _ _ _ _ _ hm]
    simp [ampl_left a hm]

end F17
