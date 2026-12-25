module

public import F17.MoreSeparable

/-!
# F17, the beam splitter on two-mode vectors

The output amplitudes `⟨m, n| U V⟩` of a square-summable two-mode vector `V` (`outAmpTM`), the
isometry `∑_{m,n} |⟨m, n| U V⟩|² = ‖V‖²` (`hasSum_outAmpTM_sq`), the output columns (`colTM`), and
the form `sesq α W V = ⟨U W, (D(2α)(-1)^{a†a} ⊗ 1) U V⟩`, bounded by `‖W‖ ‖V‖` (`norm_sesq_le`).

* A mixture `R = ∑_c |V_c⟩⟨V_c|` of two-mode vectors with `∑_c ‖V_c‖² = 1` is a two-mode state
  (`isTwoModeState_of_vectors`), `bsOutput R` is a state, and its Wigner function is
  `(2/π) ∑_c sesq α V_c V_c` (`bsOutput_twoMode`).
* Every two-mode state is such a mixture (`IsTwoModeState.exists_vectors`, from
  `IsState.exists_vectors` through a bijection `ℕ ≃ ℕ × ℕ`), and so is every separable state
  (`IsSeparable.exists_vectors`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-- Square-summable two-mode vectors. -/
abbrev Ell2TM := lp (fun _ : ℕ × ℕ => ℂ) 2

lemma hasSum_norm_sq_TM (V : Ell2TM) : HasSum (fun p => ‖V p‖ ^ 2) (‖V‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) V

lemma memℓp_TM {f : ℕ × ℕ → ℂ} (hf : Summable fun p => ‖f p‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using hf)

/-! ### The output amplitudes -/

/-- `⟨m, n| U V⟩` for a two-mode vector `V`; only the inputs `|j, m + n - j⟩` contribute. -/
def outAmpTM (V : ℕ × ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + n + 1), V (j, m + n - j) * beamSplitter j (m + n - j) m n

/-- On the block of total photon number `N`, the beam splitter keeps the squared norm. -/
lemma outAmpTM_block (V : ℕ × ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), outAmpTM V m (N - m) * star (outAmpTM V m (N - m)) =
    ∑ j ∈ Finset.range (N + 1), V (j, N - j) * star (V (j, N - j)) := by
  set R := Finset.range (N + 1)
  set x : ℕ → ℂ := fun j => V (j, N - j) with hx
  have e : ∀ m ∈ R, outAmpTM V m (N - m) =
      ∑ j ∈ R, x j * beamSplitter j (N - j) m (N - m) := fun m hm => by
    rw [outAmpTM, show m + (N - m) = N by simp only [R, Finset.mem_range] at hm; omega]
  calc ∑ m ∈ R, outAmpTM V m (N - m) * star (outAmpTM V m (N - m))
      = ∑ m ∈ R, ∑ j ∈ R, ∑ j' ∈ R, x j * star (x j') *
          (beamSplitter j (N - j) m (N - m) * beamSplitter j' (N - j') m (N - m)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [e m hm, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [star_mul', star_beamSplitter]
        ring
    _ = ∑ j ∈ R, ∑ j' ∈ R, x j * star (x j') *
          ∑ m ∈ R, beamSplitter j (N - j) m (N - m) * beamSplitter j' (N - j') m (N - m) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j ∈ R, x j * star (x j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j ≤ N := by simp only [R, Finset.mem_range] at hj; omega
        rw [Finset.sum_eq_single j (fun j' hj' hne => ?_) (fun h => absurd hj h)]
        · rw [beamSplitter_orth N hjN hjN, ite_eq_left rfl, mul_one]
        · rw [beamSplitter_orth N hjN (by simp only [R, Finset.mem_range] at hj'; omega),
            ite_eq_right (Ne.symm hne), mul_zero]

/-- **The beam splitter is an isometry on two-mode vectors.** -/
theorem hasSum_outAmpTM_sq {V : ℕ × ℕ → ℂ} {s : ℝ} (hV : HasSum (fun p => ‖V p‖ ^ 2) s) :
    HasSum (fun p : ℕ × ℕ => ‖outAmpTM V p.1 p.2‖ ^ 2) s := by
  have hblock : HasSum (fun N => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ‖V p‖ ^ 2) s := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hV).sigma
      (fun n => hasSum_fintype _)
    refine h3.congr_fun fun N => ?_
    rw [← Finset.sum_coe_sort]
    rfl
  refine hasSum_prod_of_blocks (fun p => by positivity) (hblock.congr_fun fun N => ?_)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Complex.ofReal_injective
  push_cast
  have e1 : ∀ m, ((‖outAmpTM V m (N - m)‖ : ℝ) : ℂ) ^ 2 =
      outAmpTM V m (N - m) * star (outAmpTM V m (N - m)) := fun m => by
    rw [← ofReal_norm_sq]
    push_cast
    rfl
  have e2 : ∀ j, ((‖V (j, N - j)‖ : ℝ) : ℂ) ^ 2 = V (j, N - j) * star (V (j, N - j)) :=
    fun j => by
    rw [← ofReal_norm_sq]
    push_cast
    rfl
  simp only [e1, e2]
  exact outAmpTM_block V N

lemma outAmpTM_sub (V W : ℕ × ℕ → ℂ) (m n : ℕ) :
    outAmpTM V m n - outAmpTM W m n = outAmpTM (V - W) m n := by
  simp only [outAmpTM, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The output columns and the form `sesq` -/

section Columns

variable (V : Ell2TM)

lemma hasSum_outAmpTM_sq' :
    HasSum (fun p : ℕ × ℕ => ‖outAmpTM V p.2 p.1‖ ^ 2) (‖V‖ ^ 2) :=
  (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hasSum_outAmpTM_sq (hasSum_norm_sq_TM V))

/-- The output column `m ↦ ⟨m, n| U V⟩`. -/
def outColTM (n : ℕ) : Ell2 :=
  ⟨fun m => outAmpTM V m n, memℓp_two ((hasSum_outAmpTM_sq' V).summable.prod_factor n)⟩

lemma outColTM_apply (n m : ℕ) : outColTM V n m = outAmpTM V m n := rfl

lemma hasSum_outColTM_sq : HasSum (fun n => ‖outColTM V n‖ ^ 2) (‖V‖ ^ 2) :=
  (hasSum_outAmpTM_sq' V).prod_fiberwise fun n => hasSum_norm_sq (outColTM V n)

/-- The output `U V` as the sequence of its columns. -/
def colTM : Ell2Seq := ⟨outColTM V, memℓp_seq (hasSum_outColTM_sq V).summable⟩

lemma norm_colTM : ‖colTM V‖ = ‖V‖ :=
  norm_eq_of_hasSum (norm_nonneg _) (hasSum_outColTM_sq V)

end Columns

lemma colTM_sub (V W : Ell2TM) : colTM V - colTM W = colTM (V - W) := by
  refine lp.ext (funext fun n => lp.ext (funext fun m => ?_))
  simp only [FunLike.coe_sub, Pi.sub_apply]
  show outAmpTM V m n - outAmpTM W m n = outAmpTM ⇑(V - W) m n
  rw [FunLike.coe_sub, outAmpTM_sub]

/-- `⟨U W, (D(2α) (-1)^{a†a} ⊗ 1) U V⟩`. -/
def sesq (α : ℂ) (W V : Ell2TM) : ℂ := inner ℂ (colTM W) (appW α (colTM V))

lemma norm_sesq_le (α : ℂ) (W V : Ell2TM) : ‖sesq α W V‖ ≤ ‖W‖ * ‖V‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [norm_appW, norm_colTM, norm_colTM])

lemma norm_sesq_sub (α : ℂ) (V W : Ell2TM) :
    ‖sesq α V V - sesq α W W‖ ≤ ‖V - W‖ * (‖V‖ + ‖W‖) := by
  have h := norm_quad_sub α (colTM V) (colTM W)
  rwa [colTM_sub, norm_colTM, norm_colTM, norm_colTM] at h

lemma sesq_eq_tsum (α : ℂ) (W V : Ell2TM) :
    sesq α W V = ∑' n, inner ℂ (outColTM W n) (wigOp α (outColTM V n)) :=
  lp.inner_eq_tsum _ _

/-! ### Mixtures of two-mode vectors -/

lemma bsConj_twoMode (V : ℕ × ℕ → ℂ) (p p' : ℕ × ℕ) :
    bsConj (fun q q' => V q * star (V q')) p p' =
      outAmpTM V p.1 p.2 * star (outAmpTM V p'.1 p'.2) := by
  unfold bsConj outAmpTM
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [star_mul', star_beamSplitter]
  ring

/-- **The output of a mixture of two-mode vectors**: a state, with Wigner function
`(2/π) ∑_c sesq α V_c V_c`. -/
theorem bsOutput_twoMode {κ : Type*} (V : κ → Ell2TM) (hw : HasSum (fun c => ‖V c‖ ^ 2) 1)
    {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : ∀ p p', HasSum (fun c => V c p * star (V c p')) (R p p')) :
    IsState (bsOutput R) ∧
      ∀ α, HasSum (fun c => 2 / Real.pi * sesq α (V c) (V c)) (wigner (bsOutput R) α) := by
  set v : ℕ × κ → Ell2 := fun q => outColTM (V q.2) q.1 with hv
  have hW : HasSum (fun q => ‖v q‖ ^ 2) 1 := by
    have h : HasSum (fun q : κ × ℕ => ‖outColTM (V q.1) q.2‖ ^ 2) 1 :=
      hasSum_prod_of_nonneg (f := fun q : κ × ℕ => ‖outColTM (V q.1) q.2‖ ^ 2)
        (fun q => by positivity) (fun c => hasSum_outColTM_sq (V c)) hw
    exact (Equiv.prodComm κ ℕ).hasSum_iff.1 h
  have hρ : ∀ m m', HasSum (fun q => v q m * star (v q m')) (bsOutput R m m') := by
    intro m m'
    have hsq : ∀ m, Summable fun q => ‖v q m‖ ^ 2 := fun m =>
      Summable.of_nonneg_of_le (fun q => by positivity)
        (fun q => pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm two_ne_zero (v q) m) 2)
        hW.summable
    have hs := summable_mul_star (hsq m) (hsq m')
    have hRc : ∀ q q', HasSum (fun c => (fun p p' => V c p * star (V c p')) q q') (R q q') :=
      hR
    have hn : ∀ n, HasSum (fun c => v (n, c) m * star (v (n, c) m'))
        (bsConj R (m, n) (m', n)) := fun n =>
      (hasSum_bsConj hRc (m, n) (m', n)).congr_fun fun c => by
        rw [bsConj_twoMode]
        rfl
    have e := (hs.hasSum.prod_fiberwise hn).tsum_eq
    unfold bsOutput
    rw [e]
    exact hs.hasSum
  refine ⟨isState_mixture hW hρ, fun α => ?_⟩
  have hm := (Equiv.prodComm κ ℕ).hasSum_iff.2 (mixture_wigner α hW hρ)
  have hc : ∀ c, HasSum (fun n => 2 / Real.pi * inner ℂ (v (n, c)) (wigOp α (v (n, c))))
      (2 / Real.pi * sesq α (V c) (V c)) := fun c => by
    rw [sesq_eq_tsum, ← tsum_mul_left]
    exact (hm.summable.prod_factor c).hasSum
  exact hm.prod_fiberwise hc

/-- A mixture of two-mode vectors of total weight one is a two-mode state. -/
theorem isTwoModeState_of_vectors {κ : Type*} (V : κ → Ell2TM)
    (hw : HasSum (fun c => ‖V c‖ ^ 2) 1) {R : ℕ × ℕ → ℕ × ℕ → ℂ}
    (hR : ∀ p p', HasSum (fun c => V c p * star (V c p')) (R p p')) : IsTwoModeState R := by
  refine ⟨fun v => ?_, ?_⟩
  · set s := v.support
    have h : HasSum (fun c => (∑ p ∈ s, star (v p) * V c p) * star (∑ p ∈ s, star (v p) * V c p))
        (∑ p ∈ s, ∑ p' ∈ s, star (v p) * R p p' * v p') := by
      have h1 := hasSum_sum fun p (_ : p ∈ s) => hasSum_sum fun p' (_ : p' ∈ s) =>
        ((hR p p').mul_left (star (v p))).mul_right (v p')
      refine h1.congr_fun fun c => ?_
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [star_mul', star_star]
      ring
    exact h.nonneg fun c => mul_star_self_nonneg _
  · have h1 : HasSum (fun q : κ × (ℕ × ℕ) => ‖V q.1 q.2‖ ^ 2) 1 :=
      hasSum_prod_of_nonneg (f := fun q : κ × (ℕ × ℕ) => ‖V q.1 q.2‖ ^ 2)
        (fun q => by positivity) (fun c => hasSum_norm_sq_TM (V c)) hw
    have h2 := Complex.hasSum_ofReal.2 ((Equiv.prodComm (ℕ × ℕ) κ).hasSum_iff.2 h1)
    have h3 := h2.prod_fiberwise fun p => (hR p p).congr_fun fun c => by
      show ((‖V c p‖ ^ 2 : ℝ) : ℂ) = V c p * star (V c p)
      rw [ofReal_norm_sq]
    rwa [Complex.ofReal_one] at h3

/-- **Every two-mode state is a countable mixture of two-mode vectors.** -/
theorem IsTwoModeState.exists_vectors {R : ℕ × ℕ → ℕ × ℕ → ℂ} (h : IsTwoModeState R) :
    ∃ V : ℕ → Ell2TM, HasSum (fun l => ‖V l‖ ^ 2) 1 ∧
      ∀ p p', HasSum (fun l => V l p * star (V l p')) (R p p') := by
  set e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  have hρ : IsState fun m n => R (e m) (e n) := by
    refine ⟨fun v => ?_, (e.hasSum_iff (f := fun p => R p p)).2 h.2⟩
    set w := Finsupp.equivMapDomain e v
    have hw : ∀ m, w (e m) = v m := fun m => by
      rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    have hmem : ∀ m, m ∈ v.support ↔ e m ∈ w.support := fun m => by
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hw]
    have key : ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * R (e m) (e n) * v n =
        ∑ p ∈ w.support, ∑ p' ∈ w.support, star (w p) * R p p' * w p' :=
      Finset.sum_equiv e hmem fun m _ => Finset.sum_equiv e hmem fun n _ => by rw [hw, hw]
    show 0 ≤ ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * R (e m) (e n) * v n
    rw [key]
    exact h.1 w
  obtain ⟨a, ha1, ha2⟩ := hρ.exists_vectors
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Ell2TM, ∀ l p, V l p = a l (e.symm p) :=
    ⟨fun l => ⟨fun p => a l (e.symm p), memℓp_TM
      ((e.symm.summable_iff (f := fun m => ‖a l m‖ ^ 2)).2 (hasSum_norm_sq (a l)).summable)⟩,
      fun l p => rfl⟩
  refine ⟨V, ha1.congr_fun fun l => ?_, fun p p' => ?_⟩
  · refine (hasSum_norm_sq_TM (V l)).unique ?_
    refine ((e.symm.hasSum_iff (f := fun m => ‖a l m‖ ^ 2)).2 (hasSum_norm_sq (a l))).congr_fun
      fun p => ?_
    rw [hV]
    rfl
  · have h2 := ha2 (e.symm p) (e.symm p')
    simp only [Equiv.apply_symm_apply] at h2
    refine h2.congr_fun fun l => ?_
    rw [hV, hV]

/-! ### Separable states as mixtures of two-mode vectors -/

lemma hasSum_tensor_sq (x y : Ell2) :
    HasSum (fun p : ℕ × ℕ => ‖x p.1 * y p.2‖ ^ 2) (‖x‖ ^ 2 * ‖y‖ ^ 2) :=
  ((hasSum_norm_sq x).mul (hasSum_norm_sq y) (Summable.mul_of_nonneg
    (hasSum_norm_sq x).summable (hasSum_norm_sq y).summable (fun _ => by positivity)
    (fun _ => by positivity))).congr_fun fun p => by rw [norm_mul, mul_pow]

/-- The product vector `x ⊗ y`. -/
def tensorTM (x y : Ell2) : Ell2TM :=
  ⟨fun p => x p.1 * y p.2, memℓp_TM (hasSum_tensor_sq x y).summable⟩

lemma tensorTM_apply (x y : Ell2) (p : ℕ × ℕ) : tensorTM x y p = x p.1 * y p.2 := rfl

lemma norm_tensorTM_sq (x y : Ell2) : ‖tensorTM x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
  (hasSum_norm_sq_TM _).unique (hasSum_tensor_sq x y)

/-- A separable state is a countable mixture of product vectors (the construction of
`separableBeamSplitterStatesWignerPositive`). -/
theorem IsSeparable.exists_product_vectors {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hRs : IsSeparable R) :
    ∃ ψ χ : ℕ × (ℕ × ℕ) → Ell2, HasSum (fun c => ‖ψ c‖ ^ 2 * ‖χ c‖ ^ 2) 1 ∧
      ∀ q q', HasSum (fun c => productState (pureState (ψ c)) (pureState (χ c)) q q')
        (R q q') := by
  obtain ⟨w, ρA, ρB, hw0, hw1, hA, hB, hR⟩ := hRs
  choose a ha1 ha2 using fun i => (hA i).exists_vectors
  choose b hb1 hb2 using fun i => (hB i).exists_vectors
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ × (ℕ × ℕ) → Ell2, ∀ c, ψ c = ((√(w c.1) : ℝ) : ℂ) • a c.1 c.2.1 :=
    ⟨_, fun c => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ × (ℕ × ℕ) → Ell2, ∀ c, χ c = b c.1 c.2.2 := ⟨_, fun c => rfl⟩
  have hab : ∀ i, Summable fun l : ℕ × ℕ => ‖a i l.1‖ ^ 2 * ‖b i l.2‖ ^ 2 := fun i =>
    Summable.mul_of_nonneg (ha1 i).summable (hb1 i).summable (fun _ => by positivity)
      (fun _ => by positivity)
  have hfibw : ∀ i, HasSum (fun l : ℕ × ℕ => w i * (‖a i l.1‖ ^ 2 * ‖b i l.2‖ ^ 2)) (w i) :=
    fun i => by
    have h := ((ha1 i).mul (hb1 i) (hab i)).mul_left (w i)
    rwa [mul_one, mul_one] at h
  have hW : HasSum (fun c : ℕ × (ℕ × ℕ) => w c.1 * (‖a c.1 c.2.1‖ ^ 2 * ‖b c.1 c.2.2‖ ^ 2)) 1 :=
    hasSum_prod_of_nonneg (fun c => mul_nonneg (hw0 _) (by positivity)) hfibw hw1
  refine ⟨ψ, χ, hW.congr_fun fun c => ?_, fun q q' => ?_⟩
  · rw [hψ, hχ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 _)]
    ring
  obtain ⟨j, k⟩ := q
  obtain ⟨j', k'⟩ := q'
  set t : ℕ × (ℕ × ℕ) → ℂ := fun c => (w c.1 : ℂ) *
    ((a c.1 c.2.1 j * star (a c.1 c.2.1 j')) * (b c.1 c.2.2 k * star (b c.1 c.2.2 k'))) with ht
  have hterm : ∀ c, productState (pureState (ψ c)) (pureState (χ c)) (j, k) (j', k') = t c :=
    fun c => by
    simp only [productState, hψ, hχ, ht, pureState_smul, Real.mul_self_sqrt (hw0 _)]
    simp only [pureState]
    ring
  have hxy : ∀ i (l : ℕ × ℕ), ‖(a i l.1 j * star (a i l.1 j')) * (b i l.2 k * star (b i l.2 k'))‖
      ≤ ‖a i l.1‖ ^ 2 * ‖b i l.2‖ ^ 2 := fun i l => by
    rw [norm_mul]
    exact mul_le_mul (norm_mul_star_le _ _ _) (norm_mul_star_le _ _ _) (norm_nonneg _)
      (by positivity)
  have hts : Summable t := Summable.of_norm_bounded hW.summable fun c => by
    have e : ‖t c‖ = w c.1 * ‖(a c.1 c.2.1 j * star (a c.1 c.2.1 j')) *
        (b c.1 c.2.2 k * star (b c.1 c.2.2 k'))‖ := by
      simp only [ht]
      rw [norm_mul (w c.1 : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    rw [e]
    exact mul_le_mul_of_nonneg_left (hxy c.1 c.2) (hw0 _)
  have hfib : ∀ i, HasSum (fun l : ℕ × ℕ => t (i, l))
      ((w i : ℂ) * productState (ρA i) (ρB i) (j, k) (j', k')) := fun i => by
    have hx := Summable.of_norm_bounded (hab i) (hxy i)
    simp only [productState]
    exact ((ha2 i j j').mul (hb2 i k k') hx).mul_left _
  have e := (hts.hasSum.prod_fiberwise hfib).unique (hR (j, k) (j', k'))
  rw [← e]
  exact hts.hasSum.congr_fun hterm

/-- **A separable state is a countable mixture of two-mode vectors.** -/
theorem IsSeparable.exists_vectors {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hRs : IsSeparable R) :
    ∃ V : ℕ × (ℕ × ℕ) → Ell2TM, HasSum (fun c => ‖V c‖ ^ 2) 1 ∧
      ∀ p p', HasSum (fun c => V c p * star (V c p')) (R p p') := by
  obtain ⟨ψ, χ, hw, hR⟩ := hRs.exists_product_vectors
  refine ⟨fun c => tensorTM (ψ c) (χ c), hw.congr_fun fun c => norm_tensorTM_sq _ _,
    fun p p' => (hR p p').congr_fun fun c => ?_⟩
  simp only [tensorTM_apply, productState, pureState, star_mul']
  ring

/-- **Separable states are two-mode states.** -/
theorem IsSeparable.isTwoModeState {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hRs : IsSeparable R) :
    IsTwoModeState R := by
  obtain ⟨V, hw, hR⟩ := hRs.exists_vectors
  exact isTwoModeState_of_vectors V hw hR

end F17
