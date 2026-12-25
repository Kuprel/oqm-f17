module

public import F17.MoreMixture
public import F17.MoreBSPositive

/-!
# F17, beam-splitter states of square-summable inputs are Wigner-positive

`outputAmplitudeL2` and `beamSplitterStateL2` of `F17/Defs.lean` (version 2) define the
beam-splitter state for inputs of infinite Fock support. On finitely supported inputs they agree
with `beamSplitterState` of version 1 (`beamSplitterStateL2_finsupp`).

* The beam splitter keeps the total photon number and is orthogonal on each block
  (`beamSplitter_orth`), so `∑_{m,n} |⟨m, n| U (ψ ⊗ χ)⟩|² = ‖ψ‖² ‖χ‖²`
  (`hasSum_outputAmplitudeL2_sq`).
* Hence the output state is the mixture `∑ₙ |aₙ⟩⟨aₙ|` of its columns `aₙ = ⟨·, n| U (ψ ⊗ χ)⟩`, a
  state, with Wigner function `(2/π) bsQuad α ψ χ`, `bsQuad α ψ χ = ∑ₙ ⟨aₙ, D(2α)(-1)^{a†a} aₙ⟩`
  (`wigner_beamSplitterStateL2`).
* `bsQuad` is continuous in `(ψ, χ)`: `|bsQuad ψ χ - bsQuad ψ' χ'|` is at most
  `‖U(ψ⊗χ) - U(ψ'⊗χ')‖ (‖ψ‖‖χ‖ + ‖ψ'‖‖χ'‖)` (`norm_quad_sub`, `colL_sub`). For the truncations
  of `ψ`, `χ` to finitely many levels it is `(π/2)` times the Wigner function of a beam-splitter
  state of `Defs.lean`, so `≥ 0` (`wigner_beamSplitterState`). In the limit, `bsQuad α ψ χ ≥ 0`
  (`bsQuad_nonneg`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-! ### The beam splitter is an isometry -/

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- On the block of total photon number `N`, the beam splitter keeps the squared norm. -/
lemma outputAmplitudeL2_block (ψ χ : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
      outputAmplitudeL2 ψ χ m (N - m) * star (outputAmplitudeL2 ψ χ m (N - m)) =
    ∑ j ∈ Finset.range (N + 1), ψ j * χ (N - j) * star (ψ j * χ (N - j)) := by
  set R := Finset.range (N + 1)
  set x : ℕ → ℂ := fun j => ψ j * χ (N - j) with hx
  have e : ∀ m ∈ R, outputAmplitudeL2 ψ χ m (N - m) =
      ∑ j ∈ R, x j * beamSplitter j (N - j) m (N - m) := fun m hm => by
    rw [outputAmplitudeL2, show m + (N - m) = N by simp only [R, Finset.mem_range] at hm; omega]
  calc ∑ m ∈ R, outputAmplitudeL2 ψ χ m (N - m) * star (outputAmplitudeL2 ψ χ m (N - m))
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

/-- A nonnegative family on `ℕ × ℕ` sums to the sum of its sums over the antidiagonals. -/
lemma hasSum_prod_of_blocks {f : ℕ × ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {a : ℝ}
    (h : HasSum (fun N => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, f p) a) : HasSum f a := by
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff]
  have hfib : ∀ N, HasSum (fun c : Finset.HasAntidiagonal.antidiagonal N =>
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, c⟩)
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, f p) := fun N => by
    rw [← Finset.sum_coe_sort]
    exact hasSum_fintype _
  exact h.sigma_of_hasSum hfib ((summable_sigma_of_nonneg fun x => hf _).2
    ⟨fun N => (hfib N).summable, h.summable.congr fun N => ((hfib N).tsum_eq).symm⟩)

/-- **The beam splitter is an isometry**: `∑_{m,n} |⟨m, n| U (ψ ⊗ χ)⟩|² = ‖ψ‖² ‖χ‖²`. -/
theorem hasSum_outputAmplitudeL2_sq {ψ χ : ℕ → ℂ} {s t : ℝ}
    (hψ : HasSum (fun j => ‖ψ j‖ ^ 2) s) (hχ : HasSum (fun k => ‖χ k‖ ^ 2) t) :
    HasSum (fun p : ℕ × ℕ => ‖outputAmplitudeL2 ψ χ p.1 p.2‖ ^ 2) (s * t) := by
  have hprod : HasSum (fun p : ℕ × ℕ => ‖ψ p.1‖ ^ 2 * ‖χ p.2‖ ^ 2) (s * t) :=
    hψ.mul hχ (Summable.mul_of_nonneg hψ.summable hχ.summable (fun _ => by positivity)
      (fun _ => by positivity))
  have hblock : HasSum (fun N => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ‖ψ p.1‖ ^ 2 * ‖χ p.2‖ ^ 2) (s * t) := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hprod).sigma
      (fun n => hasSum_fintype _)
    refine h3.congr_fun fun N => ?_
    rw [← Finset.sum_coe_sort]
    rfl
  refine hasSum_prod_of_blocks (fun p => by positivity) (hblock.congr_fun fun N => ?_)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Complex.ofReal_injective
  push_cast
  have e1 : ∀ m, ((‖outputAmplitudeL2 ψ χ m (N - m)‖ : ℝ) : ℂ) ^ 2 =
      outputAmplitudeL2 ψ χ m (N - m) * star (outputAmplitudeL2 ψ χ m (N - m)) := fun m => by
    rw [← ofReal_norm_sq]
    push_cast
    rfl
  have e2 : ∀ j, ((‖ψ j‖ : ℝ) : ℂ) ^ 2 * ((‖χ (N - j)‖ : ℝ) : ℂ) ^ 2 =
      ψ j * χ (N - j) * star (ψ j * χ (N - j)) := fun j => by
    rw [← ofReal_norm_sq, norm_mul, mul_pow]
    push_cast
    rfl
  simp only [e1, e2]
  exact outputAmplitudeL2_block ψ χ N

/-! ### The output columns -/

lemma summable_norm_mul_star {ι : Type*} {f g : ι → ℂ} (hf : Summable fun n => ‖f n‖ ^ 2)
    (hg : Summable fun n => ‖g n‖ ^ 2) : Summable fun n => ‖f n * star (g n)‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ((hf.add hg).div_const 2)
  rw [norm_mul, norm_star]
  have := two_mul_le_add_sq ‖f n‖ ‖g n‖
  linarith

lemma summable_mul_star {ι : Type*} {f g : ι → ℂ} (hf : Summable fun n => ‖f n‖ ^ 2)
    (hg : Summable fun n => ‖g n‖ ^ 2) : Summable fun n => f n * star (g n) :=
  (summable_norm_mul_star hf hg).of_norm

section Columns

variable (ψ χ : Ell2)

lemma hasSum_amp_sq :
    HasSum (fun p : ℕ × ℕ => ‖outputAmplitudeL2 ψ χ p.1 p.2‖ ^ 2) (‖ψ‖ ^ 2 * ‖χ‖ ^ 2) :=
  hasSum_outputAmplitudeL2_sq (hasSum_norm_sq ψ) (hasSum_norm_sq χ)

lemma hasSum_amp_sq' :
    HasSum (fun p : ℕ × ℕ => ‖outputAmplitudeL2 ψ χ p.2 p.1‖ ^ 2) (‖ψ‖ ^ 2 * ‖χ‖ ^ 2) :=
  (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hasSum_amp_sq ψ χ)

/-- The output column `aₙ = ⟨·, n| U (ψ ⊗ χ)⟩`. -/
def outCol (n : ℕ) : Ell2 :=
  ⟨fun m => outputAmplitudeL2 ψ χ m n, memℓp_two ((hasSum_amp_sq' ψ χ).summable.prod_factor n)⟩

lemma outCol_apply (n m : ℕ) : outCol ψ χ n m = outputAmplitudeL2 ψ χ m n := rfl

lemma hasSum_outCol_sq : HasSum (fun n => ‖outCol ψ χ n‖ ^ 2) (‖ψ‖ ^ 2 * ‖χ‖ ^ 2) :=
  (hasSum_amp_sq' ψ χ).prod_fiberwise fun n => hasSum_norm_sq (outCol ψ χ n)

/-- The output state is the mixture of its columns. -/
lemma hasSum_beamSplitterStateL2 (m m' : ℕ) :
    HasSum (fun n => outCol ψ χ n m * star (outCol ψ χ n m')) (beamSplitterStateL2 ψ χ m m') :=
  (summable_mul_star ((hasSum_amp_sq ψ χ).summable.prod_factor m)
    ((hasSum_amp_sq ψ χ).summable.prod_factor m')).hasSum

end Columns

/-! ### Sequences of vectors -/

/-- Square-summable sequences of vectors of `ℓ²(ℕ)`. -/
abbrev Ell2Seq := lp (fun _ : ℕ => Ell2) 2

lemma memℓp_seq {F : ℕ → Ell2} (hF : Summable fun n => ‖F n‖ ^ 2) : Memℓp F 2 :=
  memℓp_gen (by simpa using hF)

lemma hasSum_norm_sq_seq (F : Ell2Seq) : HasSum (fun n => ‖F n‖ ^ 2) (‖F‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) F

lemma norm_eq_of_hasSum {F : Ell2Seq} {a : ℝ} (ha : 0 ≤ a)
    (h : HasSum (fun n => ‖F n‖ ^ 2) (a ^ 2)) : ‖F‖ = a :=
  (pow_left_inj₀ (norm_nonneg _) ha two_ne_zero).1 ((hasSum_norm_sq_seq F).unique h)

/-- The output `U (ψ ⊗ χ)` as the sequence of its columns. -/
def colL (ψ χ : Ell2) : Ell2Seq := ⟨outCol ψ χ, memℓp_seq (hasSum_outCol_sq ψ χ).summable⟩

lemma norm_colL (ψ χ : Ell2) : ‖colL ψ χ‖ = ‖ψ‖ * ‖χ‖ :=
  norm_eq_of_hasSum (by positivity) (by rw [mul_pow]; exact hasSum_outCol_sq ψ χ)

lemma outputAmplitudeL2_sub (ψ ψ' χ χ' : ℕ → ℂ) (m n : ℕ) :
    outputAmplitudeL2 ψ χ m n - outputAmplitudeL2 ψ' χ' m n =
      outputAmplitudeL2 (ψ - ψ') χ m n + outputAmplitudeL2 ψ' (χ - χ') m n := by
  simp only [outputAmplitudeL2, Pi.sub_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma colL_sub (ψ ψ' χ χ' : Ell2) :
    colL ψ χ - colL ψ' χ' = colL (ψ - ψ') χ + colL ψ' (χ - χ') := by
  refine lp.ext (funext fun n => lp.ext (funext fun m => ?_))
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply]
  show outputAmplitudeL2 ψ χ m n - outputAmplitudeL2 ψ' χ' m n =
    outputAmplitudeL2 ⇑(ψ - ψ') χ m n + outputAmplitudeL2 ψ' ⇑(χ - χ') m n
  rw [FunLike.coe_sub, FunLike.coe_sub, outputAmplitudeL2_sub]

/-- `D(2α) (-1)^{a†a}` applied to every vector of a sequence. -/
def appW (α : ℂ) (F : Ell2Seq) : Ell2Seq :=
  ⟨fun n => wigOp α (F n),
    memℓp_seq ((hasSum_norm_sq_seq F).summable.congr fun n => by rw [norm_wigOp])⟩

lemma norm_appW (α : ℂ) (F : Ell2Seq) : ‖appW α F‖ = ‖F‖ :=
  norm_eq_of_hasSum (norm_nonneg _) ((hasSum_norm_sq_seq F).congr_fun fun n => by
    show ‖wigOp α (F n)‖ ^ 2 = ‖F n‖ ^ 2
    rw [norm_wigOp])

lemma appW_sub (α : ℂ) (F G : Ell2Seq) : appW α (F - G) = appW α F - appW α G := by
  refine lp.ext (funext fun n => ?_)
  simp only [FunLike.coe_sub, Pi.sub_apply]
  show wigOp α ((F - G) n) = wigOp α (F n) - wigOp α (G n)
  rw [FunLike.coe_sub, Pi.sub_apply, map_sub]

/-! ### The Wigner function of the output -/

/-- `∑ₙ ⟨aₙ, D(2α) (-1)^{a†a} aₙ⟩` for the columns `aₙ` of `U (ψ ⊗ χ)`. -/
def bsQuad (α : ℂ) (ψ χ : Ell2) : ℂ := inner ℂ (colL ψ χ) (appW α (colL ψ χ))

lemma bsQuad_eq_tsum (α : ℂ) (ψ χ : Ell2) :
    bsQuad α ψ χ = ∑' n, inner ℂ (outCol ψ χ n) (wigOp α (outCol ψ χ n)) :=
  lp.inner_eq_tsum _ _

/-- The Wigner function of the output is `(2/π) bsQuad`. -/
theorem wigner_beamSplitterStateL2 (α : ℂ) (ψ χ : Ell2) :
    wigner (beamSplitterStateL2 ψ χ) α = 2 / Real.pi * bsQuad α ψ χ := by
  have h := mixture_wigner α (hasSum_outCol_sq ψ χ) (hasSum_beamSplitterStateL2 ψ χ)
  rw [← h.tsum_eq, tsum_mul_left, bsQuad_eq_tsum]

lemma norm_quad_sub (α : ℂ) (F G : Ell2Seq) :
    ‖inner ℂ F (appW α F) - inner ℂ G (appW α G)‖ ≤ ‖F - G‖ * (‖F‖ + ‖G‖) := by
  have e : inner ℂ F (appW α F) - inner ℂ G (appW α G) =
      inner ℂ (F - G) (appW α F) + inner ℂ G (appW α (F - G)) := by
    rw [appW_sub, inner_sub_left, inner_sub_right]
    ring
  rw [e]
  calc _ ≤ ‖inner ℂ (F - G) (appW α F)‖ + ‖inner ℂ G (appW α (F - G))‖ := norm_add_le _ _
    _ ≤ ‖F - G‖ * ‖appW α F‖ + ‖G‖ * ‖appW α (F - G)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖F - G‖ * (‖F‖ + ‖G‖) := by
        rw [norm_appW, norm_appW]
        ring

/-- `bsQuad` is continuous. -/
lemma tendsto_bsQuad (α : ℂ) {ψ χ : Ell2} {ψs χs : ℕ → Ell2}
    (hψ : Filter.Tendsto ψs Filter.atTop (nhds ψ))
    (hχ : Filter.Tendsto χs Filter.atTop (nhds χ)) :
    Filter.Tendsto (fun N => bsQuad α (ψs N) (χs N)) Filter.atTop (nhds (bsQuad α ψ χ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hψ
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hχ
  have h := ((h1.mul hχ.norm).add ((tendsto_const_nhds (x := ‖ψ‖)).mul h2)).mul
    ((hψ.norm.mul hχ.norm).add (tendsto_const_nhds (x := ‖ψ‖ * ‖χ‖)))
  rw [zero_mul, mul_zero, add_zero, zero_mul] at h
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h
  calc ‖bsQuad α (ψs N) (χs N) - bsQuad α ψ χ‖
      ≤ ‖colL (ψs N) (χs N) - colL ψ χ‖ * (‖colL (ψs N) (χs N)‖ + ‖colL ψ χ‖) :=
        norm_quad_sub α _ _
    _ ≤ (‖ψs N - ψ‖ * ‖χs N‖ + ‖ψ‖ * ‖χs N - χ‖) * (‖ψs N‖ * ‖χs N‖ + ‖ψ‖ * ‖χ‖) := by
        rw [colL_sub, norm_colL, norm_colL]
        refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) (by positivity)
        rw [norm_colL, norm_colL]

/-! ### Finitely supported inputs -/

lemma outputAmplitudeL2_eq_double (ψ χ : ℕ → ℂ) (m n : ℕ) :
    outputAmplitudeL2 ψ χ m n = ∑ j ∈ Finset.range (m + n + 1), ∑ k ∈ Finset.range (m + n + 1),
      ψ j * χ k * beamSplitter j k m n := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_eq_single (m + n - j) (fun k _ hk => ?_) (fun hk => ?_)]
  · rw [beamSplitter_eq_zero (by omega), mul_zero]
  · exact absurd (Finset.mem_range.2 (by omega)) hk

lemma outputAmplitude_eq_double (ψ χ : ℕ →₀ ℂ) (m n : ℕ) :
    outputAmplitude ψ χ m n = ∑ j ∈ Finset.range (m + n + 1), ∑ k ∈ Finset.range (m + n + 1),
      ψ j * χ k * beamSplitter j k m n := by
  set R := Finset.range (m + n + 1)
  have hz : ∀ j k, (j ∉ R ∨ k ∉ R) → ψ j * χ k * beamSplitter j k m n = 0 := fun j k h => by
    rw [beamSplitter_eq_zero (by simp only [R, Finset.mem_range] at h; omega), mul_zero]
  have h1 : ∀ j, ∑ k ∈ χ.support, ψ j * χ k * beamSplitter j k m n =
      ∑ k ∈ R, ψ j * χ k * beamSplitter j k m n := fun j => by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := R)) (fun k _ hk => by
        rw [Finsupp.notMem_support_iff.1 hk, mul_zero, zero_mul]),
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := χ.support))
        (fun k _ hk => hz j k (Or.inr hk))]
  unfold outputAmplitude
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_subset (Finset.subset_union_left (s₂ := R)) (fun j _ hj =>
      Finset.sum_eq_zero fun k _ => by rw [Finsupp.notMem_support_iff.1 hj, zero_mul, zero_mul]),
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := ψ.support))
      (fun j _ hj => Finset.sum_eq_zero fun k _ => hz j k (Or.inl hj))]

/-- **On finitely supported inputs `beamSplitterStateL2` is `beamSplitterState`.** -/
theorem beamSplitterStateL2_finsupp (ψ χ : ℕ →₀ ℂ) :
    beamSplitterStateL2 ψ χ = beamSplitterState ψ χ := by
  funext m m'
  unfold beamSplitterStateL2 beamSplitterState
  simp only [outputAmplitudeL2_eq_double, outputAmplitude_eq_double]

/-- The truncation of `ψ` to the Fock levels below `N`. -/
def truncL (ψ : Ell2) (N : ℕ) : Ell2 := ∑ i ∈ Finset.range N, lp.single 2 i (ψ i)

lemma truncL_apply (ψ : Ell2) (N j : ℕ) : truncL ψ N j = if j < N then ψ j else 0 := by
  rw [truncL, FunLike.coe_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma tendsto_truncL (ψ : Ell2) : Filter.Tendsto (truncL ψ) Filter.atTop (nhds ψ) :=
  (lp.hasSum_single ENNReal.ofNat_ne_top ψ).tendsto_sum_nat

/-- The truncation as a finitely supported vector. -/
def truncF (ψ : Ell2) (N : ℕ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.range N) (fun j => if j < N then ψ j else 0) fun j hj => by
    rw [Finset.mem_range]
    by_contra h
    exact hj (ite_eq_right h)

lemma coe_truncF (ψ : Ell2) (N : ℕ) : ⇑(truncF ψ N) = ⇑(truncL ψ N) :=
  funext fun j => by rw [truncF, Finsupp.onFinset_apply, truncL_apply]

lemma bsQuad_truncL_nonneg (α : ℂ) (ψ χ : Ell2) (N : ℕ) :
    0 ≤ bsQuad α (truncL ψ N) (truncL χ N) := by
  have h1 := wigner_beamSplitterStateL2 α (truncL ψ N) (truncL χ N)
  rw [← coe_truncF, ← coe_truncF, beamSplitterStateL2_finsupp, wigner_beamSplitterState] at h1
  have hπ : (2 / Real.pi : ℂ) ≠ 0 :=
    div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [← mul_left_cancel₀ hπ h1]
  exact mul_star_self_nonneg _

/-- **`bsQuad α ψ χ ≥ 0`** for all square-summable `ψ`, `χ`. -/
theorem bsQuad_nonneg (α : ℂ) (ψ χ : Ell2) : 0 ≤ bsQuad α ψ χ :=
  ge_of_tendsto' (tendsto_bsQuad α (tendsto_truncL ψ) (tendsto_truncL χ)) fun N =>
    bsQuad_truncL_nonneg α ψ χ N

lemma two_div_pi_nonneg : (0 : ℂ) ≤ 2 / Real.pi := by
  have e : (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact Complex.zero_le_real.2 (div_nonneg zero_le_two Real.pi_pos.le)

/-- **Item 6a for square-summable inputs.** -/
theorem beamSplitterStatesWignerPositiveL2 : BeamSplitterStatesWignerPositiveL2 := by
  refine ⟨beamSplitterStateL2_finsupp, fun ψ χ hψ hχ => ?_⟩
  set Ψ : Ell2 := ⟨ψ, memℓp_two hψ.summable⟩
  set X : Ell2 := ⟨χ, memℓp_two hχ.summable⟩
  have hΨ : ‖Ψ‖ ^ 2 = 1 := (hasSum_norm_sq Ψ).unique hψ
  have hX : ‖X‖ ^ 2 = 1 := (hasSum_norm_sq X).unique hχ
  have hw := hasSum_outCol_sq Ψ X
  rw [hΨ, hX, one_mul] at hw
  refine ⟨isState_mixture hw (hasSum_beamSplitterStateL2 Ψ X), fun α => ?_⟩
  show 0 ≤ wigner (beamSplitterStateL2 Ψ X) α
  rw [wigner_beamSplitterStateL2]
  exact mul_nonneg two_div_pi_nonneg (bsQuad_nonneg α Ψ X)

end F17
