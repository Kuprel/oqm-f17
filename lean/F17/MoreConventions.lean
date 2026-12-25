module

public import F17.MoreBeamSplitter
public import F17.Output

/-!
# F17, other beam-splitter conventions give the same state for the family

For the inputs `ψ_{±a} = (|0⟩ ± a|2⟩)/√(1+a²)` the output amplitudes of the beam splitter of
`Defs.lean` are `ampl a m n / (1 + a²)` (`outputAmplitude_family`). The other conventions
change them only by signs:
* exchanging the two inputs replaces `a` by `-a`, which multiplies the amplitude at `(m, n)` by
  `(-1)^m` (`ampl_neg`);
* the opposite sign `U₋ = (-1)^{b†b} U (-1)^{b†b}` (`beamSplitterNeg_eq`) multiplies it by `(-1)^n`,
  as the inputs have even photon numbers.
Signs `u m v n` change the reduced states only by the factors `u m u m'` and `v n v n'`
(`keepFirst_signs`, `keepSecond_signs`), and the beam-splitter state has nonzero entries
only between levels of the same parity (`blockMat_odd`). Keeping the second mode instead of
the first gives the same state because the amplitudes are symmetric in `m` and `n` (`ampl_symm`).
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-! ### Signs in the amplitudes -/

lemma keepFirst_signs (A : ℕ → ℕ → ℂ) (u v : ℕ → ℂ) (hv : ∀ n, v n * star (v n) = 1)
    (m m' : ℕ) :
    keepFirst (fun m n => u m * v n * A m n) m m' = u m * star (u m') * keepFirst A m m' := by
  unfold keepFirst
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [star_mul', star_mul']
  linear_combination (u m * star (u m') * A m n * star (A m' n)) * hv n

lemma keepSecond_signs (A : ℕ → ℕ → ℂ) (u v : ℕ → ℂ) (hu : ∀ m, u m * star (u m) = 1)
    (n n' : ℕ) :
    keepSecond (fun m n => u m * v n * A m n) n n' = v n * star (v n') * keepSecond A n n' := by
  unfold keepSecond
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [star_mul', star_mul']
  linear_combination (v n * star (v n') * A m n * star (A m n')) * hu m

lemma neg_one_pow_mul_star (e m : ℕ) : (-1 : ℂ) ^ (e * m) * star ((-1 : ℂ) ^ (e * m)) = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow]
  simp

/-- The beam-splitter state of the family connects only levels of the same parity. -/
lemma blockMat_odd {p₀ p₁ p₂ p₄ y : ℝ} {m m' : ℕ} (h : ¬Even (m + m')) :
    blockMat p₀ p₁ p₂ p₄ y m m' = 0 := by
  unfold blockMat
  split <;> first | rfl | exact absurd (by decide) h

lemma parity_blockMat (p₀ p₁ p₂ p₄ y : ℝ) (e m m' : ℕ) :
    (-1 : ℂ) ^ (e * m) * star ((-1 : ℂ) ^ (e * m')) * blockMat p₀ p₁ p₂ p₄ y m m' =
      blockMat p₀ p₁ p₂ p₄ y m m' := by
  rw [star_pow, star_neg, star_one, ← pow_add, ← mul_add]
  by_cases h : Even (m + m')
  · rw [(h.mul_left e).neg_one_pow, one_mul]
  · rw [blockMat_odd h, mul_zero]

/-! ### The amplitudes of the family -/

/-- The amplitudes are symmetric in the two output modes. -/
lemma ampl_symm (a : ℝ) (m n : ℕ) : ampl a m n = ampl a n m := by
  by_cases h : m ∈ levels ∧ n ∈ levels
  · obtain ⟨hm, hn⟩ := h
    simp only [levels, Finset.mem_insert, Finset.mem_singleton] at hm hn
    rcases hm with rfl | rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl | rfl <;> rfl
  · rcases not_and_or.1 h with h | h
    · rw [ampl_left a h, ampl_right a n h]
    · rw [ampl_right a m h, ampl_left a h]

/-- Replacing `a` by `-a` multiplies the amplitude at `(m, n)` by `(-1)^m`. -/
lemma ampl_neg (a : ℝ) (m n : ℕ) : ampl (-a) m n = (-1) ^ m * ampl a m n := by
  unfold ampl
  split <;> simp
  ring

/-- The amplitudes of the family, divided by `1 + a²`. -/
def famAmp (a : ℝ) (m n : ℕ) : ℂ := ((ampl a m n / (1 + a ^ 2) : ℝ) : ℂ)

lemma keepFirst_famAmp (a : ℝ) :
    keepFirst (famAmp a) = beamSplitterState (evenState a) (evenState (-a)) := by
  funext m m'
  unfold keepFirst beamSplitterState
  refine tsum_congr fun n => ?_
  rw [outputAmplitude_family, outputAmplitude_family, famAmp, famAmp]

lemma keepSecond_famAmp (a : ℝ) :
    keepSecond (famAmp a) = beamSplitterState (evenState a) (evenState (-a)) := by
  rw [← keepFirst_famAmp]
  funext n n'
  unfold keepFirst keepSecond
  refine tsum_congr fun m => ?_
  rw [famAmp, famAmp, famAmp, famAmp, ampl_symm a m n, ampl_symm a m n']

/-- Amplitudes `(-1)^(e m) (-1)^(d n) famAmp a m n` give the same states, whichever mode is kept. -/
lemma keep_signs (a : ℝ) (e d : ℕ) :
    keepFirst (fun m n => (-1) ^ (e * m) * (-1) ^ (d * n) * famAmp a m n) =
        beamSplitterState (evenState a) (evenState (-a)) ∧
      keepSecond (fun m n => (-1) ^ (e * m) * (-1) ^ (d * n) * famAmp a m n) =
        beamSplitterState (evenState a) (evenState (-a)) := by
  constructor
  · funext m m'
    rw [keepFirst_signs _ _ _ (neg_one_pow_mul_star d), keepFirst_famAmp,
      beamSplitterState_family, parity_blockMat]
  · funext n n'
    rw [keepSecond_signs _ _ _ (neg_one_pow_mul_star e), keepSecond_famAmp,
      beamSplitterState_family, parity_blockMat]

lemma evenState_even (a : ℝ) {k : ℕ} (hk : k ∈ (evenState a).support) : Even k := by
  have := evenState_support a hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> decide

/-- With the opposite sign, the amplitudes of even inputs change by `(-1)^n`. -/
lemma outputAmplitudeOf_neg (a b : ℝ) (m n : ℕ) :
    outputAmplitudeOf beamSplitterNeg (evenState a) (evenState b) m n =
      (-1) ^ n * outputAmplitude (evenState a) (evenState b) m n := by
  unfold outputAmplitudeOf outputAmplitude
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [beamSplitterNeg_eq, pow_add, (evenState_even b hk).neg_one_pow]
  ring

/-- The amplitudes of all four conventions, for either order of the inputs. -/
lemma outputAmplitudeOf_family (a : ℝ) {U : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hU : U = beamSplitter ∨ U = beamSplitterNeg) {b : ℝ} (hb : b = a ∨ b = -a) :
    ∃ e d : ℕ, outputAmplitudeOf U (evenState b) (evenState (-b)) =
      fun m n => (-1) ^ (e * m) * (-1) ^ (d * n) * famAmp a m n := by
  have hpos : ∀ m n, outputAmplitude (evenState b) (evenState (-b)) m n =
      (-1) ^ ((if b = a then 0 else 1) * m) * famAmp a m n := by
    intro m n
    rw [outputAmplitude_family]
    rcases hb with rfl | rfl
    · simp [famAmp]
    · by_cases h : -a = a
      · have ha : a = 0 := by linarith
        subst ha
        simp [famAmp]
      · rw [ite_eq_right h, famAmp, ampl_neg, neg_sq]
        push_cast
        ring
  rcases hU with rfl | rfl
  · refine ⟨if b = a then 0 else 1, 0, funext fun m => funext fun n => ?_⟩
    rw [zero_mul, pow_zero, mul_one, ← hpos]
    rfl
  · refine ⟨if b = a then 0 else 1, 1, funext fun m => funext fun n => ?_⟩
    rw [outputAmplitudeOf_neg, hpos, one_mul]
    ring

/-- **Item 2.** The other beam-splitter conventions give the same state for the family. -/
theorem beamSplitterConventions : BeamSplitterConventions := by
  refine ⟨exp_neg_bsBlock, beamSplitterNeg_eq, fun a U hU p hp => ?_⟩
  have hU' : U = beamSplitter ∨ U = beamSplitterNeg := by simpa using hU
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, (b = a ∨ b = -a) ∧ p = (evenState b, evenState (-b)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨-a, Or.inr rfl, by rw [neg_neg]⟩
  obtain ⟨e, d, h⟩ := outputAmplitudeOf_family a hU' hb
  rw [h]
  exact keep_signs a e d

end F17
