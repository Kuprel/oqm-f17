module

public import F17.MoreSqueezedNorm
public import F17.MoreThermal
public import F17.Main

/-!
# F17, without the Fock-bounded hypothesis the answer is negative

For `r ≠ 0` the squeezed vacua `S(r)|0⟩` and `S(-r)|0⟩` are unit vectors with infinite Fock
support (`MoreSqueezedNorm`). The beam splitter maps them to a two-mode squeezed vacuum, whose
reduced state is the thermal state `σ = ∑ (1 - s) s^m |m⟩⟨m|`, `s = tanh² r` (`MoreSqueezedOutput`).
Its Wigner function is the Gaussian `(2/π) (1 - s)/(1 + s) e^{-2|α|²(1-s)/(1+s)}` (`MoreThermal`).

The diagonal perturbations `σ ± ε (|0⟩⟨0| - |1⟩⟨1|)` with `ε = (1 - s) s / (2 (1 + s)²)` are still
states, and their Wigner functions `W_σ(α) ± ε (2/π) e^{-2|α|²} (2 - 4|α|²)` stay nonnegative,
because `e^{x} ≥ 1 + x` makes the Gaussian dominate (`thermalPert_mem`). So `σ` is the midpoint of
two different Wigner-positive states and is not an extreme point (`squeezedVacuaNotExtreme`).
-/

open scoped Nat ComplexOrder

@[expose] public noncomputable section

namespace F17

/-- The direction `|0⟩⟨0| - |1⟩⟨1|` of the perturbation. -/
def pertDelta (m : ℕ) : ℝ := if m = 0 then 1 else if m = 1 then -1 else 0

/-- The weights of `σ + c (|0⟩⟨0| - |1⟩⟨1|)`. -/
def pertWeights (s c : ℝ) (m : ℕ) : ℝ := thermal s m + c * pertDelta m

/-- The size `ε = (1 - s) s / (2 (1 + s)²)` of the perturbation. -/
def pertSize (s : ℝ) : ℝ := (1 - s) * s / (2 * (1 + s) ^ 2)

lemma pertSize_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < pertSize s :=
  div_pos (mul_pos (by linarith) h0) (by positivity)

lemma pertWeights_nonneg {s c : ℝ} (h0 : 0 < s) (h1 : s < 1) (hc : |c| ≤ pertSize s) (m : ℕ) :
    0 ≤ pertWeights s c m := by
  have hε1 : pertSize s ≤ (1 - s) * s := by
    unfold pertSize
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) h0.le
    nlinarith [mul_nonneg this (show 0 ≤ 2 * (1 + s) ^ 2 - 1 by nlinarith)]
  have hε0 : pertSize s ≤ 1 - s := le_trans hε1 (by nlinarith)
  have hcl := abs_le.1 hc
  unfold pertWeights pertDelta thermal
  rcases m with _ | _ | m
  · simp only [pow_zero, mul_one, ite_true]
    linarith
  · simp
    linarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
    exact mul_nonneg (by linarith) (pow_nonneg h0.le _)

lemma hasSum_pertWeights {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (c : ℝ) :
    HasSum (pertWeights s c) 1 := by
  have hd : HasSum (fun m => c * pertDelta m) 0 := by
    have h : HasSum (fun m => c * pertDelta m) (∑ m ∈ Finset.range 2, c * pertDelta m) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by
        rw [Finset.mem_range] at hm
        rw [pertDelta, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
    simpa [Finset.sum_range_succ, pertDelta] using h
  have h := (hasSum_thermal_one h0.le h1).add hd
  rw [add_zero] at h
  exact h

/-- The Wigner series of the perturbed state. -/
lemma hasSum_pertWigner {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (c u : ℝ) :
    HasSum (fun m => pertWeights s c m * (Real.exp (-u / 2) * laguerre m 0 u) * (-1) ^ m)
      ((1 - s) / (1 + s) * Real.exp (-u / 2) * Real.exp (u * s / (1 + s)) +
        c * Real.exp (-u / 2) * (2 - u)) := by
  have hd : HasSum (fun m => c * pertDelta m * (Real.exp (-u / 2) * laguerre m 0 u) * (-1) ^ m)
      (c * Real.exp (-u / 2) * (2 - u)) := by
    have h : HasSum (fun m => c * pertDelta m * (Real.exp (-u / 2) * laguerre m 0 u) * (-1) ^ m)
        (∑ m ∈ Finset.range 2,
          c * pertDelta m * (Real.exp (-u / 2) * laguerre m 0 u) * (-1) ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by
        rw [Finset.mem_range] at hm
        rw [pertDelta, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_mul,
          zero_mul]
    convert h using 1
    simp [Finset.sum_range_succ, pertDelta, laguerre]
    ring
  convert (hasSum_thermal h0 h1 u).add hd using 1
  funext m
  simp only [pertWeights]
  ring

/-- **The perturbed states are Wigner-positive** for `|c| ≤ ε`. -/
theorem thermalPert_mem {s c : ℝ} (h0 : 0 < s) (h1 : s < 1) (hc : |c| ≤ pertSize s) :
    diagState (pertWeights s c) ∈ WignerPositive := by
  refine ⟨isState_diag (pertWeights_nonneg h0 h1 hc) (hasSum_pertWeights h0 h1 c), fun α => ?_⟩
  set u := ‖2 * α‖ ^ 2 with hu_def
  have hV := hasSum_pertWigner (c := c) h0.le h1 u
  have hC : HasSum (fun m => (pertWeights s c m : ℂ) * (displacement (2 * α) m m * (-1) ^ m))
      (((1 - s) / (1 + s) * Real.exp (-u / 2) * Real.exp (u * s / (1 + s)) +
        c * Real.exp (-u / 2) * (2 - u) : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.2 hV).congr_fun fun m => ?_
    rw [displacement_diag, ← hu_def]
    push_cast
    ring
  rw [wigner_diag, hC.tsum_eq]
  have hu : 0 ≤ u := by positivity
  have hA : 0 < 1 + s := by linarith
  have hE : 1 + u * s / (1 + s) ≤ Real.exp (u * s / (1 + s)) := by
    have := Real.add_one_le_exp (u * s / (1 + s))
    linarith
  have hcu : -(pertSize s * (2 + u)) ≤ c * (2 - u) := by
    have h2u : |2 - u| ≤ 2 + u := abs_le.2 ⟨by linarith, by linarith⟩
    have hab : |c * (2 - u)| ≤ pertSize s * (2 + u) := by
      rw [abs_mul]
      exact mul_le_mul hc h2u (abs_nonneg _) (pertSize_pos h0 h1).le
    linarith [neg_abs_le (c * (2 - u))]
  have key : 0 ≤ (1 - s) / (1 + s) * (1 + u * s / (1 + s)) - pertSize s * (2 + u) := by
    have e1 : (1 - s) / (1 + s) * (1 + u * s / (1 + s)) - pertSize s * (2 + u) =
        (1 - s) / (1 + s) ^ 2 + u * ((1 - s) * s) / (2 * (1 + s) ^ 2) := by
      unfold pertSize
      field_simp
      ring
    rw [e1]
    exact add_nonneg (div_nonneg (by linarith) (by positivity))
      (div_nonneg (mul_nonneg hu (mul_nonneg (by linarith) h0.le)) (by positivity))
  have hκ : 0 ≤ (1 - s) / (1 + s) := div_nonneg (by linarith) hA.le
  have hpos : 0 ≤ (1 - s) / (1 + s) * Real.exp (-u / 2) * Real.exp (u * s / (1 + s)) +
      c * Real.exp (-u / 2) * (2 - u) := by
    calc 0 ≤ Real.exp (-u / 2) *
          ((1 - s) / (1 + s) * (1 + u * s / (1 + s)) - pertSize s * (2 + u)) :=
          mul_nonneg (Real.exp_pos _).le key
      _ ≤ Real.exp (-u / 2) * ((1 - s) / (1 + s) * Real.exp (u * s / (1 + s)) + c * (2 - u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith [mul_le_mul_of_nonneg_left hE hκ]
      _ = _ := by ring
  have e2 : (2 / (Real.pi : ℂ)) * (((1 - s) / (1 + s) * Real.exp (-u / 2) *
      Real.exp (u * s / (1 + s)) + c * Real.exp (-u / 2) * (2 - u) : ℝ) : ℂ) =
      ((2 / Real.pi * ((1 - s) / (1 + s) * Real.exp (-u / 2) * Real.exp (u * s / (1 + s)) +
        c * Real.exp (-u / 2) * (2 - u)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e2]
  exact Complex.zero_le_real.2 (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hpos)

lemma thermal_midpoint (s c : ℝ) : diagState (thermal s) =
    (1 / 2 : ℝ) • (diagState (pertWeights s c) + diagState (pertWeights s (-c))) := by
  funext m n
  simp only [Pi.smul_apply, Pi.add_apply, diagState, pertWeights]
  split_ifs
  · rw [Complex.real_smul]
    push_cast
    ring
  · simp

lemma thermalPert_ne {s c : ℝ} (hc : c ≠ 0) :
    diagState (pertWeights s c) ≠ diagState (pertWeights s (-c)) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [diagState, pertWeights, pertDelta, ite_true, mul_one, Complex.ofReal_inj] at h00
  exact hc (by linarith)

/-- **Item 6b.** Without the Fock-bounded hypothesis the answer is negative: for `r ≠ 0` the
beam-splitter state of the squeezed vacua `S(r)|0⟩`, `S(-r)|0⟩` is a Wigner-positive state that is
not an extreme point of `D₊`. -/
theorem squeezedVacuaNotExtreme : SqueezedVacuaNotExtreme := by
  intro r hr
  have hs0 : 0 < Real.tanh r ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (tanh_ne_zero hr)))
  have hs1 : Real.tanh r ^ 2 < 1 := tanh_sq_lt_one r
  have hσ : beamSplitterStateL2 (squeezedVacuum r) (squeezedVacuum (-r)) =
      diagState (thermal (Real.tanh r ^ 2)) := by
    funext m m'
    rw [beamSplitterStateL2_squeezed]
    rfl
  have hε := pertSize_pos hs0 hs1
  have hle : |pertSize (Real.tanh r ^ 2)| ≤ pertSize (Real.tanh r ^ 2) := (abs_of_pos hε).le
  have hle' : |-pertSize (Real.tanh r ^ 2)| ≤ pertSize (Real.tanh r ^ 2) := by
    rw [abs_neg]
    exact hle
  refine ⟨hasSum_norm_squeezedVacuum r, hasSum_norm_squeezedVacuum (-r),
    squeezedVacuum_unbounded hr, squeezedVacuum_unbounded (neg_ne_zero.2 hr), ?_, ?_⟩
  · have h := thermalPert_mem hs0 hs1 (c := 0) (by rw [abs_zero]; exact hε.le)
    have e : pertWeights (Real.tanh r ^ 2) 0 = thermal (Real.tanh r ^ 2) := by
      funext m
      simp [pertWeights]
    rw [hσ, ← e]
    exact h
  · rw [hσ]
    exact notMem_extremePoints_of_midpoint (thermalPert_mem hs0 hs1 hle)
      (thermalPert_mem hs0 hs1 hle') (thermalPert_ne hε.ne') (thermal_midpoint _ _)

end F17
