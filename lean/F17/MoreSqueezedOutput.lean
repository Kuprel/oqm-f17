module

public import F17.MoreSqueezedNorm
public import F17.CheckBeamSplitter

/-!
# F17, the beam splitter maps two opposite squeezed vacua to a two-mode squeezed vacuum

In terms of creation operators `S(±r)|0⟩ ∝ exp(∓ (tanh r / 2) a†²)|0⟩`, and the beam splitter maps
`-(a† - b†)²/2 + (a† + b†)²/2 = 2 a† b†`, so the output is `∝ exp(tanh r a† b†)|0, 0⟩`. In
coefficients this is the polynomial identity `((X + 1)² - (X - 1)²)^M = (4X)^M`, expanded by the
binomial theorem (`squeeze_poly`, `squeeze_coeff`). The result is
`⟨m, n| U (S(r)|0⟩ ⊗ S(-r)|0⟩) = δ_{mn} tanh^m r / cosh r` (`outputAmplitudeL2_squeezed`), and the
reduced state is diagonal with the thermal weights `(1 - tanh² r) tanh^{2m} r`
(`beamSplitterStateL2_squeezed`).
-/

open scoped Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-- The real amplitudes of `S(r)|0⟩`. -/
def svR (r : ℝ) (n : ℕ) : ℝ :=
  if Even n then
    √(Real.cosh r)⁻¹ * (-Real.tanh r) ^ (n / 2) * √(n ! : ℝ) / (2 ^ (n / 2) * (n / 2)! : ℝ)
  else 0

lemma squeezedVacuum_eq (r : ℝ) (n : ℕ) : squeezedVacuum r n = (svR r n : ℂ) := by
  unfold squeezedVacuum svR
  split_ifs <;> simp

/-- `∑_{p+q=M} (-1)^p/(p! q!) (X-1)^{2p} (X+1)^{2q} = 4^M X^M / M!`, by the binomial theorem
for `(-(X-1)² + (X+1)²)^M = (4X)^M`. -/
lemma squeeze_poly (M : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal M, C ((-1) ^ x.1 / (x.1 ! * x.2 ! : ℝ)) *
      ((X - 1) ^ (2 * x.1) * (X + 1) ^ (2 * x.2) : ℝ[X]) = C (4 ^ M / M ! : ℝ) * X ^ M := by
  have h := add_pow' (-(X - 1 : ℝ[X]) ^ 2) ((X + 1) ^ 2) M
  have h4 : -(X - 1 : ℝ[X]) ^ 2 + (X + 1) ^ 2 = C 4 * X := by
    rw [show (C 4 : ℝ[X]) = 4 from rfl]
    ring
  rw [h4, mul_pow, ← C_pow] at h
  have hM : (M ! : ℝ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  have e : C (4 ^ M / M ! : ℝ) * X ^ M = C (1 / M ! : ℝ) * (C (4 ^ M) * X ^ M) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp
  rw [e, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨p, q⟩ := x
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  subst hx
  simp only
  have hc : ((p + q).choose p : ℝ) * p ! * q ! = (p + q)! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  have hs : ((-1) ^ p / (p ! * q ! : ℝ)) = 1 / (p + q)! * ((p + q).choose p * (-1) ^ p) := by
    have := p.factorial_ne_zero
    have := q.factorial_ne_zero
    have : ((p + q).choose p : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [← hc]
    field_simp
  have hp : (-(X - 1 : ℝ[X]) ^ 2) ^ p = C ((-1) ^ p) * (X - 1) ^ (2 * p) := by
    rw [neg_pow ((X - 1 : ℝ[X]) ^ 2) p, ← pow_mul, C_pow, C_neg, C_1]
  rw [nsmul_eq_mul, ← C_eq_natCast, hp, ← pow_mul (X + 1 : ℝ[X]), hs, C_mul, C_mul]
  ring

/-- The coefficients of `squeeze_poly`. -/
lemma squeeze_coeff (M m : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal M, (-1) ^ x.1 / (x.1 ! * x.2 ! : ℝ) *
      splitCoeff (2 * x.1) (2 * x.2) m = if m = M then (4 ^ M / M ! : ℝ) else 0 := by
  have h := congrArg (fun P : ℝ[X] => P.coeff m) (squeeze_poly M)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at h
  exact h

lemma sum_range_even (g : ℕ → ℝ) (hg : ∀ j, ¬Even j → g j = 0) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M + 1), g j =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal M, g (2 * x.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x => g (2 * x.1)) M]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hg (2 * M + 1) fun ⟨k, hk⟩ => by omega, add_zero,
      Finset.sum_range_succ _ (M + 1)]
    simp only [show 2 * M + 1 + 1 = 2 * (M + 1) by ring]

/-- One term of the output amplitude. -/
lemma svR_term (r : ℝ) (p q m n : ℕ) :
    svR r (2 * p) * svR (-r) (2 * q) *
      (splitScale (2 * p) (2 * q) m n * splitCoeff (2 * p) (2 * q) m) =
    (Real.cosh r)⁻¹ * Real.tanh r ^ (p + q) * √(m ! * n ! : ℝ) / 4 ^ (p + q) *
      ((-1) ^ p / (p ! * q ! : ℝ) * splitCoeff (2 * p) (2 * q) m) := by
  simp only [svR, even_two_mul, ite_true, Nat.mul_div_cancel_left _ two_pos, Real.cosh_neg,
    Real.tanh_neg, neg_neg, splitScale]
  have hc := Real.cosh_pos r
  have h1 : √(Real.cosh r)⁻¹ * √(Real.cosh r)⁻¹ = (Real.cosh r)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.2 hc.le)
  have hp : (0 : ℝ) < (2 * p)! := by exact_mod_cast (2 * p).factorial_pos
  have hq : (0 : ℝ) < (2 * q)! := by exact_mod_cast (2 * q).factorial_pos
  have h2 : √((2 * p)! : ℝ) * √((2 * q)! : ℝ) * √(m ! * n ! / ((2 * p)! * (2 * q)!) : ℝ) =
      √(m ! * n ! : ℝ) := by
    rw [← Real.sqrt_mul hp.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h3 : √2 ^ (2 * p + 2 * q) = (2 : ℝ) ^ (p + q) := by
    rw [← mul_add, pow_mul, Real.sq_sqrt zero_le_two]
  have h4 : (4 : ℝ) ^ (p + q) = 2 ^ p * 2 ^ q * 2 ^ (p + q) := by
    rw [← pow_add, ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [h3, h4, neg_pow, pow_add]
  have := p.factorial_ne_zero
  have := q.factorial_ne_zero
  calc _ = (√(Real.cosh r)⁻¹ * √(Real.cosh r)⁻¹) *
        (√((2 * p)! : ℝ) * √((2 * q)! : ℝ) * √(m ! * n ! / ((2 * p)! * (2 * q)!) : ℝ)) *
        ((-1) ^ p * Real.tanh r ^ p * Real.tanh r ^ q * splitCoeff (2 * p) (2 * q) m /
          (2 ^ p * p ! * (2 ^ q * q !) * 2 ^ (p + q))) := by ring
    _ = _ := by
      rw [h1, h2]
      field_simp
      ring

/-- The output amplitude as a real sum. -/
lemma sum_squeezed (r : ℝ) (m n : ℕ) :
    ∑ j ∈ Finset.range (m + n + 1), svR r j * svR (-r) (m + n - j) *
      (splitScale j (m + n - j) m n * splitCoeff j (m + n - j) m) =
    if m = n then Real.tanh r ^ m / Real.cosh r else 0 := by
  rcases Nat.even_or_odd (m + n) with ⟨M, hM⟩ | ⟨M, hM⟩
  · rw [show m + n = 2 * M by omega, sum_range_even _ (fun j hj => by simp [svR, hj]) M]
    have e : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal M,
        svR r (2 * x.1) * svR (-r) (2 * M - 2 * x.1) *
        (splitScale (2 * x.1) (2 * M - 2 * x.1) m n * splitCoeff (2 * x.1) (2 * M - 2 * x.1) m) =
        (Real.cosh r)⁻¹ * Real.tanh r ^ M * √(m ! * n ! : ℝ) / 4 ^ M *
          ((-1) ^ x.1 / (x.1 ! * x.2 ! : ℝ) * splitCoeff (2 * x.1) (2 * x.2) m) := by
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [show 2 * M - 2 * x.1 = 2 * x.2 by omega, svR_term, hx]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, squeeze_coeff]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left (by omega), ite_eq_left rfl, show M = m by omega]
      have := m.factorial_ne_zero
      have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
      field_simp
    · rw [ite_eq_right (by omega : m ≠ M), ite_eq_right hmn, mul_zero]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases Nat.even_or_odd j with hje | hjo
    · have : ¬ Even (m + n - j) := by
        rw [Finset.mem_range] at hj
        obtain ⟨k, hk⟩ := hje
        rintro ⟨l, hl⟩
        omega
      simp [svR, this]
    · simp [svR, Nat.not_even_iff_odd.2 hjo]

/-- **The output is a two-mode squeezed vacuum**:
`⟨m, n| U (S(r)|0⟩ ⊗ S(-r)|0⟩) = δ_{mn} tanh^m r / cosh r`. -/
theorem outputAmplitudeL2_squeezed (r : ℝ) (m n : ℕ) :
    outputAmplitudeL2 (squeezedVacuum r) (squeezedVacuum (-r)) m n =
      if m = n then ((Real.tanh r ^ m / Real.cosh r : ℝ) : ℂ) else 0 := by
  have hterm : ∀ j ∈ Finset.range (m + n + 1), squeezedVacuum r j *
      squeezedVacuum (-r) (m + n - j) * beamSplitter j (m + n - j) m n =
      ((svR r j * svR (-r) (m + n - j) *
        (splitScale j (m + n - j) m n * splitCoeff j (m + n - j) m) : ℝ) : ℂ) := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [squeezedVacuum_eq, squeezedVacuum_eq, beamSplitter_eq (by omega)]
    push_cast
    ring
  rw [outputAmplitudeL2, Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, sum_squeezed]
  split_ifs <;> simp

/-- The thermal weights `(1 - s) s^m`. -/
def thermal (s : ℝ) (m : ℕ) : ℝ := (1 - s) * s ^ m

/-- **The reduced state is thermal**: `σ = ∑ (1 - tanh² r) tanh^{2m} r |m⟩⟨m|`. -/
theorem beamSplitterStateL2_squeezed (r : ℝ) (m m' : ℕ) :
    beamSplitterStateL2 (squeezedVacuum r) (squeezedVacuum (-r)) m m' =
      if m = m' then (thermal (Real.tanh r ^ 2) m : ℂ) else 0 := by
  unfold beamSplitterStateL2
  simp_rw [outputAmplitudeL2_squeezed]
  rw [tsum_eq_single m fun n hn => by rw [ite_eq_right (Ne.symm hn), zero_mul], ite_eq_left rfl]
  by_cases h : m = m'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    rw [thermal, one_sub_tanh_sq, ← pow_mul, mul_comm 2 m, pow_mul]
    field_simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero, mul_zero]

end F17
