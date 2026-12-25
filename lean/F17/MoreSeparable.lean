module

public import F17.MoreBSL2

/-!
# F17, beam-splitter states of separable inputs are Wigner-positive

The source defines a beam-splitter state as `Tr₂[U ρ_sep U†]` for a separable two-mode state
`ρ_sep` (`bsOutput`, `IsSeparable` of `F17/Defs.lean`, version 2).

* For a product of pure states, `bsOutput` is `beamSplitterStateL2` (`bsOutput_pure`).
* Every state is a countable mixture of vectors, `ρ = ∑ₗ |aₗ⟩⟨aₗ|` with `aₗ = √T |l⟩` for its
  density operator `T` (`IsState.exists_vectors`). Hence a separable state
  `∑ᵢ wᵢ ρ_A^{(i)} ⊗ ρ_B^{(i)}` is the countable mixture `∑_c |ψ_c ⊗ χ_c⟩⟨ψ_c ⊗ χ_c|` of the
  product vectors `ψ_c = √wᵢ a_{il}`, `χ_c = b_{il'}`, `c = (i, l, l')`.
* For such a mixture, `bsOutput` is the mixture of the output columns of all `U (ψ_c ⊗ χ_c)`, a
  state, and its Wigner function is `(2/π) ∑_c bsQuad α ψ_c χ_c ≥ 0`
  (`bsOutput_mem_of_vectors`, with `bsQuad_nonneg` of `F17/MoreBSL2.lean`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-! ### Product inputs -/

lemma bsConj_pure (ψ χ : ℕ → ℂ) (p p' : ℕ × ℕ) :
    bsConj (productState (pureState ψ) (pureState χ)) p p' =
      outputAmplitudeL2 ψ χ p.1 p.2 * star (outputAmplitudeL2 ψ χ p'.1 p'.2) := by
  unfold bsConj productState pureState outputAmplitudeL2
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [star_mul', star_mul', star_beamSplitter]
  ring

/-- **For a product of pure states, `Tr₂[U ρ U†]` is `beamSplitterStateL2`.** -/
theorem bsOutput_pure (ψ χ : ℕ → ℂ) :
    bsOutput (productState (pureState ψ) (pureState χ)) = beamSplitterStateL2 ψ χ := by
  funext m m'
  unfold bsOutput beamSplitterStateL2
  simp only [bsConj_pure]

/-- `R ↦ U R U†` commutes with sums. -/
lemma hasSum_bsConj {κ : Type*} {Rc : κ → ℕ × ℕ → ℕ × ℕ → ℂ} {R : ℕ × ℕ → ℕ × ℕ → ℂ}
    (h : ∀ q q', HasSum (fun c => Rc c q q') (R q q')) (p p' : ℕ × ℕ) :
    HasSum (fun c => bsConj (Rc c) p p') (bsConj R p p') := by
  unfold bsConj
  exact hasSum_sum fun j _ => hasSum_sum fun j' _ => ((h _ _).mul_left _).mul_right _

/-! ### States as mixtures of vectors -/

/-- **Every state is a countable mixture of vectors**: `ρ = ∑ₗ |aₗ⟩⟨aₗ|`, `∑ₗ ‖aₗ‖² = 1`. -/
theorem IsState.exists_vectors {ρ : ℕ → ℕ → ℂ} (h : IsState ρ) :
    ∃ a : ℕ → Ell2, HasSum (fun l => ‖a l‖ ^ 2) 1 ∧
      ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n) := by
  set T := stateOp h
  set S := CFC.sqrt T
  have hS : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have hSS : S * S = T :=
    CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.2 (stateOp_isPositive h))
  have hsym : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y) := fun x y => hS.isSymmetric x y
  have hTS : ∀ m n, ρ m n = inner ℂ (S (fockVector m)) (S (fockVector n)) := fun m n => by
    rw [hsym, ← show (S * S) (fockVector n) = S (S (fockVector n)) from rfl, hSS, inner_stateOp]
  refine ⟨fun l => S (fockVector l), h.hasSum_diag_re.congr_fun fun l => ?_, fun m n => ?_⟩
  · show ‖S (fockVector l)‖ ^ 2 = (ρ l l).re
    rw [hTS]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (S (fockVector l))).symm
  · rw [hTS]
    refine (hasSum_fock_inner _ _).congr_fun fun l => ?_
    rw [hsym (fockVector m), inner_fockVector_left m (S (fockVector l)),
      ← hsym (fockVector l) (fockVector n), inner_fockVector_right n (S (fockVector l))]

/-! ### Mixtures of product vectors -/

/-- A nonnegative family on a product sums to the sum of its fiber sums. -/
lemma hasSum_prod_of_nonneg {α β : Type*} {f : α × β → ℝ} (hf : ∀ p, 0 ≤ f p) {g : α → ℝ}
    {a : ℝ} (hg : ∀ x, HasSum (fun y => f (x, y)) (g x)) (ha : HasSum g a) : HasSum f a := by
  have hs : Summable f := (summable_prod_of_nonneg fun p => hf p).2
    ⟨fun x => (hg x).summable, ha.summable.congr fun x => ((hg x).tsum_eq).symm⟩
  have h1 := hs.hasSum
  rwa [(h1.prod_fiberwise hg).unique ha] at h1

/-- **The output of a mixture of product vectors is Wigner-positive.** If
`R = ∑_c |ψ_c ⊗ χ_c⟩⟨ψ_c ⊗ χ_c|` with `∑_c ‖ψ_c‖² ‖χ_c‖² = 1`, then `Tr₂[U R U†]` is a state with
Wigner function `(2/π) ∑_c bsQuad α ψ_c χ_c ≥ 0`. -/
theorem bsOutput_mem_of_vectors {κ : Type*} (ψ χ : κ → Ell2)
    (hw : HasSum (fun c => ‖ψ c‖ ^ 2 * ‖χ c‖ ^ 2) 1) {R : ℕ × ℕ → ℕ × ℕ → ℂ}
    (hR : ∀ q q', HasSum (fun c => productState (pureState (ψ c)) (pureState (χ c)) q q')
      (R q q')) :
    bsOutput R ∈ WignerPositive := by
  set v : ℕ × κ → Ell2 := fun q => outCol (ψ q.2) (χ q.2) q.1 with hv
  have hW : HasSum (fun q => ‖v q‖ ^ 2) 1 := by
    have h : HasSum (fun q : κ × ℕ => ‖outCol (ψ q.1) (χ q.1) q.2‖ ^ 2) 1 :=
      hasSum_prod_of_nonneg (f := fun q : κ × ℕ => ‖outCol (ψ q.1) (χ q.1) q.2‖ ^ 2)
        (fun q => by positivity) (fun c => hasSum_outCol_sq (ψ c) (χ c)) hw
    exact (Equiv.prodComm κ ℕ).hasSum_iff.1 h
  have hρ : ∀ m m', HasSum (fun q => v q m * star (v q m')) (bsOutput R m m') := by
    intro m m'
    have hsq : ∀ m, Summable fun q => ‖v q m‖ ^ 2 := fun m =>
      Summable.of_nonneg_of_le (fun q => by positivity)
        (fun q => pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm two_ne_zero (v q) m) 2)
        hW.summable
    have hs := summable_mul_star (hsq m) (hsq m')
    have hn : ∀ n, HasSum (fun c => v (n, c) m * star (v (n, c) m'))
        (bsConj R (m, n) (m', n)) := fun n =>
      (hasSum_bsConj hR (m, n) (m', n)).congr_fun fun c => by
        rw [bsConj_pure]
        rfl
    have e := (hs.hasSum.prod_fiberwise hn).tsum_eq
    unfold bsOutput
    rw [e]
    exact hs.hasSum
  refine ⟨isState_mixture hW hρ, fun α => ?_⟩
  have hm := (Equiv.prodComm κ ℕ).hasSum_iff.2 (mixture_wigner α hW hρ)
  have hc : ∀ c, HasSum (fun n => 2 / Real.pi * inner ℂ (v (n, c)) (wigOp α (v (n, c))))
      (2 / Real.pi * bsQuad α (ψ c) (χ c)) := fun c => by
    rw [bsQuad_eq_tsum, ← tsum_mul_left]
    exact (hm.summable.prod_factor c).hasSum
  exact (hm.prod_fiberwise hc).nonneg fun c => mul_nonneg two_div_pi_nonneg (bsQuad_nonneg α _ _)

/-! ### Separable inputs -/

lemma pureState_smul (r : ℝ) (x : Ell2) (j j' : ℕ) :
    pureState ⇑((r : ℂ) • x) j j' = ((r * r : ℝ) : ℂ) * (x j * star (x j')) := by
  simp only [pureState, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma norm_mul_star_le (x : Ell2) (j j' : ℕ) : ‖x j * star (x j')‖ ≤ ‖x‖ ^ 2 := by
  rw [norm_mul, norm_star, sq]
  exact mul_le_mul (lp.norm_apply_le_norm two_ne_zero x j)
    (lp.norm_apply_le_norm two_ne_zero x j') (norm_nonneg _) (norm_nonneg _)

/-- **Beam-splitter states of separable inputs are Wigner-positive.** -/
theorem separableBeamSplitterStatesWignerPositive :
    SeparableBeamSplitterStatesWignerPositive := by
  refine ⟨bsOutput_pure, fun R ⟨w, ρA, ρB, hw0, hw1, hA, hB, hR⟩ => ?_⟩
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
  have hw : HasSum (fun c => ‖ψ c‖ ^ 2 * ‖χ c‖ ^ 2) 1 := hW.congr_fun fun c => by
    rw [hψ, hχ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 _)]
    ring
  refine bsOutput_mem_of_vectors ψ χ hw fun q q' => ?_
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

end F17
