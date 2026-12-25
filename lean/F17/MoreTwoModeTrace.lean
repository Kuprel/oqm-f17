module

public import F17.MoreTwoMode

/-!
# F17, the Wigner function of `Tr₂[U R U†]` as a limit of truncated traces

Let `G = U† (D(2α)(-1)^{a†a} ⊗ 1) U`, with matrix `⟨p'| G |p⟩ = bsKernel α p.1 p.2 p'.1 p'.2`.
For two-mode vectors `W`, `V` supported on the levels of `photonBlock N`,
`sesq α W V = ∑_{p, p'} W(p')^* ⟨p'| G |p⟩ V(p)`, a finite sum (`sesq_eq_kernel`). Hence, for a
two-mode state `R`, the truncated traces `Tr[P_N R P_N G]` (`truncTrace`) are
`∑_c sesq α (P_N V_c) (P_N V_c)` for any decomposition `R = ∑_c |V_c⟩⟨V_c|`
(`hasSum_truncTrace`), and by dominated convergence they tend to `(π/2) W_{Tr₂[U R U†]}(α)`
(`tendsto_truncTrace_wigner`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-! ### Blocks of photon numbers -/

lemma mem_photonBlock {N : ℕ} {p : ℕ × ℕ} : p ∈ photonBlock N ↔ p.1 + p.2 ≤ N := by
  simp only [photonBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma photonBlock_mono : Monotone photonBlock := fun N N' h p hp => by
  rw [mem_photonBlock] at hp ⊢
  omega

/-- For `V` supported on `photonBlock N`, `⟨m, n| U V⟩ = ∑_{p} V(p) ⟨m, n| U |p⟩`. -/
lemma outAmpTM_eq_block {N : ℕ} {V : ℕ × ℕ → ℂ} (hV : ∀ p, p ∉ photonBlock N → V p = 0)
    (m n : ℕ) :
    outAmpTM V m n = ∑ p ∈ photonBlock N, V p * beamSplitter p.1 p.2 m n := by
  set A := Finset.HasAntidiagonal.antidiagonal (m + n)
  have h1 : outAmpTM V m n = ∑ p ∈ A, V p * beamSplitter p.1 p.2 m n := by
    rw [outAmpTM, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 : ∑ p ∈ A, V p * beamSplitter p.1 p.2 m n =
      ∑ p ∈ A ∪ photonBlock N, V p * beamSplitter p.1 p.2 m n :=
    Finset.sum_subset Finset.subset_union_left fun p _ hp => by
      rw [beamSplitter_eq_zero fun h => hp (Finset.HasAntidiagonal.mem_antidiagonal.2 h.symm),
        mul_zero]
  have h3 : ∑ p ∈ photonBlock N, V p * beamSplitter p.1 p.2 m n =
      ∑ p ∈ A ∪ photonBlock N, V p * beamSplitter p.1 p.2 m n :=
    Finset.sum_subset Finset.subset_union_right fun p _ hp => by rw [hV p hp, zero_mul]
  rw [h1, h2, h3]

/-- A vector of `ℓ²(ℕ)` supported on a finite set is a finite combination of Fock states. -/
lemma eq_sum_fock {z : Ell2} {s : Finset ℕ} (hz : ∀ k, k ∉ s → z k = 0) :
    z = ∑ k ∈ s, z k • fockVector k := by
  refine lp.ext (funext fun j => ?_)
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, fockVector, lp.coeFn_single, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hz j h

/-! ### The kernel of `U† (D(2α)(-1)^{a†a} ⊗ 1) U` -/

/-- **`sesq` on vectors of bounded photon number** is the finite sum
`∑_{p', p} W(p')^* ⟨p'| U† (D(2α)(-1)^{a†a} ⊗ 1) U |p⟩ V(p)`. -/
theorem sesq_eq_kernel (α : ℂ) {N : ℕ} {W V : Ell2TM} (hW : ∀ p, p ∉ photonBlock N → W p = 0)
    (hV : ∀ p, p ∉ photonBlock N → V p = 0) :
    sesq α W V = ∑ p' ∈ photonBlock N, ∑ p ∈ photonBlock N,
      star (W p') * bsKernel α p.1 p.2 p'.1 p'.2 * V p := by
  set Bk := photonBlock N
  set S := Finset.range (N + 1)
  have hcol : ∀ X : Ell2TM, (∀ p, p ∉ Bk → X p = 0) → ∀ m n, N < m + n →
      outAmpTM X m n = 0 := by
    intro X hX m n h
    rw [outAmpTM_eq_block hX]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [beamSplitter_eq_zero (by rw [mem_photonBlock] at hp; omega), mul_zero]
  have hy : ∀ n, outColTM V n = ∑ m' ∈ S, outAmpTM V m' n • fockVector m' := fun n =>
    eq_sum_fock fun k hk => hcol V hV k n (by simp only [S, Finset.mem_range] at hk; omega)
  have hterm : ∀ n, inner ℂ (outColTM W n) (wigOp α (outColTM V n)) =
      ∑ m ∈ S, ∑ m' ∈ S, star (outAmpTM W m n) * parityKernel α m m' * outAmpTM V m' n := by
    intro n
    rw [← (hasSum_fock_inner _ _).tsum_eq, tsum_eq_sum (s := S) fun m hm => by
      rw [inner_fockVector_right, outColTM_apply,
        hcol W hW m n (by simp only [S, Finset.mem_range] at hm; omega), star_zero, zero_mul]]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_fockVector_right, hy n, map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [map_smul, inner_smul_right, inner_wigOp, outColTM_apply]
    unfold parityKernel
    ring
  have hzero : ∀ n, n ∉ S → inner ℂ (outColTM W n) (wigOp α (outColTM V n)) = 0 := by
    intro n hn
    have h0 : outColTM V n = 0 := lp.ext (funext fun m => by
      rw [outColTM_apply, hcol V hV m n (by simp only [S, Finset.mem_range] at hn; omega)]
      rfl)
    rw [h0, map_zero, inner_zero_right]
  have hexp : ∀ n m m', star (∑ p' ∈ Bk, W p' * beamSplitter p'.1 p'.2 m n) *
      parityKernel α m m' * (∑ p ∈ Bk, V p * beamSplitter p.1 p.2 m' n) =
      ∑ p' ∈ Bk, ∑ p ∈ Bk, star (W p') *
        (beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n) * V p := by
    intro n m m'
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_mul', star_beamSplitter]
    ring
  have hker : ∀ p ∈ Bk, ∀ p' ∈ Bk, ∑ n ∈ S, ∑ m ∈ S, ∑ m' ∈ S,
      beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n =
        bsKernel α p.1 p.2 p'.1 p'.2 := by
    intro p hp p' hp'
    rw [← ltriple_eq α (mem_photonBlock.1 hp) (mem_photonBlock.1 hp')]
    calc _ = ∑ m ∈ S, ∑ n ∈ S, ∑ m' ∈ S,
          beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n :=
          Finset.sum_comm
      _ = ∑ m ∈ S, ∑ m' ∈ S, ∑ n ∈ S,
          beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [sesq_eq_tsum, tsum_eq_sum (s := S) hzero]
  calc ∑ n ∈ S, inner ℂ (outColTM W n) (wigOp α (outColTM V n))
      = ∑ n ∈ S, ∑ m ∈ S, ∑ m' ∈ S, ∑ p' ∈ Bk, ∑ p ∈ Bk, star (W p') *
          (beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n) *
            V p := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hterm n]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
        rw [outAmpTM_eq_block hW, outAmpTM_eq_block hV, hexp]
    _ = ∑ p' ∈ Bk, ∑ p ∈ Bk, ∑ n ∈ S, ∑ m ∈ S, ∑ m' ∈ S, star (W p') *
          (beamSplitter p'.1 p'.2 m n * parityKernel α m m' * beamSplitter p.1 p.2 m' n) *
            V p := by
        rw [sum3_comm]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [sum3_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun p' hp' => Finset.sum_congr rfl fun p hp => ?_
        rw [← hker p hp p' hp']
        simp only [Finset.mul_sum, Finset.sum_mul]

/-! ### Truncations -/

/-- The truncation `P_N V` of a two-mode vector to the levels of `photonBlock N`. -/
def truncTM (V : Ell2TM) (N : ℕ) : Ell2TM := ∑ p ∈ photonBlock N, lp.single 2 p (V p)

lemma truncTM_apply (V : Ell2TM) (N : ℕ) (q : ℕ × ℕ) :
    truncTM V N q = if q ∈ photonBlock N then V q else 0 := by
  rw [truncTM, FunLike.coe_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]

lemma truncTM_out (V : Ell2TM) (N : ℕ) (q : ℕ × ℕ) (hq : q ∉ photonBlock N) :
    truncTM V N q = 0 := by
  rw [truncTM_apply, ite_eq_right hq]

lemma truncTM_in (V : Ell2TM) {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ photonBlock N) :
    truncTM V N q = V q := by
  rw [truncTM_apply, ite_eq_left hq]

lemma tendsto_truncTM (V : Ell2TM) : Filter.Tendsto (truncTM V) Filter.atTop (nhds V) :=
  (lp.hasSum_single ENNReal.ofNat_ne_top V).comp
    (Filter.tendsto_atTop_finset_of_monotone photonBlock_mono fun p =>
      ⟨p.1 + p.2, mem_photonBlock.2 le_rfl⟩)

lemma norm_truncTM_le (V : Ell2TM) (N : ℕ) : ‖truncTM V N‖ ≤ ‖V‖ := by
  have h := hasSum_le (fun q => by
    rw [truncTM_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity) (hasSum_norm_sq_TM (truncTM V N)) (hasSum_norm_sq_TM V)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-! ### Truncated traces -/

/-- The matrix `⟨p'| U† (D(2α)(-1)^{a†a} ⊗ 1) U |p⟩` on the levels of `photonBlock N`. -/
def kernelMat (α : ℂ) (N : ℕ) : Matrix (photonBlock N) (photonBlock N) ℂ :=
  fun p' p => bsKernel α p.1.1 p.1.2 p'.1.1 p'.1.2

/-- The truncated trace `Tr[P_N R P_N U† (D(2α)(-1)^{a†a} ⊗ 1) U]`. -/
def truncTrace (α : ℂ) (R : ℕ × ℕ → ℕ × ℕ → ℂ) (N : ℕ) : ℂ :=
  Matrix.trace (kernelMat α N * truncTwoMode R N)

lemma truncTrace_eq (α : ℂ) (R : ℕ × ℕ → ℕ × ℕ → ℂ) (N : ℕ) :
    truncTrace α R N = ∑ p' : photonBlock N, ∑ p : photonBlock N, kernelMat α N p' p * R p p' :=
  rfl

/-- For `R = ∑_c |V_c⟩⟨V_c|`, `Tr[P_N R P_N G] = ∑_c sesq α (P_N V_c) (P_N V_c)`. -/
theorem hasSum_truncTrace (α : ℂ) {κ : Type*} (V : κ → Ell2TM) {R : ℕ × ℕ → ℕ × ℕ → ℂ}
    (hR : ∀ p p', HasSum (fun c => V c p * star (V c p')) (R p p')) (N : ℕ) :
    HasSum (fun c => sesq α (truncTM (V c) N) (truncTM (V c) N)) (truncTrace α R N) := by
  rw [truncTrace_eq]
  have h := hasSum_sum (s := Finset.univ) fun (p' : photonBlock N) _ =>
    hasSum_sum (s := Finset.univ) fun (p : photonBlock N) _ =>
      (hR p p').mul_left (kernelMat α N p' p)
  refine h.congr_fun fun c => ?_
  rw [sesq_eq_kernel α (truncTM_out (V c) N) (truncTM_out (V c) N), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [truncTM_in _ p'.2, truncTM_in _ p.2]
  simp only [kernelMat]
  ring

/-- **The truncated traces tend to the Wigner function of the output**:
`(2/π) Tr[P_N R P_N G] → W_{Tr₂[U R U†]}(α)` for every two-mode state `R`. -/
theorem tendsto_truncTrace_wigner (α : ℂ) {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hRs : IsTwoModeState R) :
    Filter.Tendsto (fun N => 2 / Real.pi * truncTrace α R N) Filter.atTop
      (nhds (wigner (bsOutput R) α)) := by
  obtain ⟨V, hw, hR⟩ := hRs.exists_vectors
  have hW := ((bsOutput_twoMode V hw hR).2 α).tsum_eq
  rw [tsum_mul_left] at hW
  rw [← hW]
  refine Filter.Tendsto.const_mul _ ?_
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun N c => sesq α (truncTM (V c) N) (truncTM (V c) N))
    (g := fun c => sesq α (V c) (V c)) (bound := fun c => ‖V c‖ ^ 2) hw.summable
    (fun c => ?_) (Filter.Eventually.of_forall fun N c => ?_)
  · exact h.congr fun N => (hasSum_truncTrace α V hR N).tsum_eq
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_truncTM (V c))
    have h2 := h1.mul_const (‖V c‖ + ‖V c‖)
    rw [zero_mul] at h2
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h2
    have h3 := norm_sesq_sub α (truncTM (V c) N) (V c)
    have h4 : ‖truncTM (V c) N‖ + ‖V c‖ ≤ ‖V c‖ + ‖V c‖ := by
      linarith [norm_truncTM_le (V c) N]
    have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (truncTM (V c) N - V c))
    exact h3.trans h5
  · refine (norm_sesq_le α _ _).trans ?_
    rw [sq]
    exact mul_le_mul (norm_truncTM_le _ _) (norm_truncTM_le _ _) (norm_nonneg _) (norm_nonneg _)

end F17
