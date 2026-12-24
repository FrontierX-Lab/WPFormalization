import Papers.WP.Proof.Spectral.OperatorFormCore.CompactApproximateSpectrum

/-! An energy bound with compact local mass excludes essential spectrum below
its energy coefficient on the same closed partial operator. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [NormedSpace ℂ J] [CompleteSpace J]

/-- The local mass map need only be compact on bounded subsets of the graph. -/
theorem essentialRealSpectrum_subset_of_compact_defect
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed) (P : H →L[ℂ] J)
    (q C : ℝ)
    (hEnergy : ∀ p ∈ A.graph,
      q * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re + C * ‖P p.1‖ ^ 2)
    (hCompact : ∀ M : ℝ, 0 ≤ M →
      TotallyBounded ((fun p : H × H => P p.1) ''
        {p | p ∈ A.graph ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M})) :
    essentialRealSpectrum A ⊆ Ici q := by
  intro value hv
  by_contra hq
  have hq' : value < q := lt_of_not_ge hq
  apply hv.2
  apply isIsolatedFiniteMultiplicityEigenvalue_of_compact_approximate_sequences A hA hClosed hv.1
  intro u hu hR
  let r (n : ℕ) := A (u n) - (value : ℂ) • (u n : H)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hR.norm.eventually (gt_mem_nhds (show ‖(0 : H)‖ < 1 by simp)))
  let M := max 1 (1 + ‖(value : ℂ)‖)
  let K := (fun p : H × H => P p.1) '' {p | p ∈ A.graph ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M}
  have hTK : TotallyBounded K := hCompact M (zero_le_one.trans (le_max_left _ _))
  have hMem : ∀ᶠ n in atTop, P (u n : H) ∈ closure K := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply subset_closure
    refine ⟨((u n : H), A (u n)), ⟨A.mem_graph (u n),
      (hu n).le.trans (le_max_left _ _), ?_⟩, rfl⟩
    have hb : ‖A (u n)‖ ≤ ‖r n‖ + ‖(value : ℂ)‖ := by
      calc
        _ = ‖r n + (value : ℂ) • (u n : H)‖ := by rw [show r n = _ from rfl, sub_add_cancel]
        _ ≤ _ := by simpa only [norm_smul, hu n, mul_one] using norm_add_le (r n) ((value : ℂ) • (u n : H))
    exact (hb.trans (add_le_add_left (hN n hn).le _)).trans (le_max_right _ _)
  have hKC : IsCompact (closure K) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hTK.closure, isClosed_closure.isComplete⟩
  obtain ⟨p, _, φ, hφ, hP⟩ := hKC.isSeqCompact.subseq_of_frequently_in hMem.frequently
  let v (n : ℕ) := u (φ n)
  have hV : CauchySeq (fun n => (v n : H)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    let d (ij : ℕ × ℕ) := dist (v ij.1 : H) (v ij.2 : H)
    let err (ij : ℕ × ℕ) := dist (r (φ ij.1)) (r (φ ij.2))
    let loc (ij : ℕ × ℕ) := dist (P (v ij.1 : H)) (P (v ij.2 : H))
    have hBound (ij : ℕ × ℕ) : d ij ^ 2 ≤ (2 * err ij + C * loc ij ^ 2) / (q - value) := by
      let w : A.domain := v ij.1 - v ij.2
      let x := (w : H)
      have hx : x = (v ij.1 : H) - (v ij.2 : H) := rfl
      have hDist : ‖x‖ = d ij := by
        rw [hx]
        exact (dist_eq_norm _ _).symm
      have hx2 : ‖x‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hu, hu]; norm_num)
      have hDiff : A w - (value : ℂ) • x = r (φ ij.1) - r (φ ij.2) := by
        change A (v ij.1 - v ij.2) - (value : ℂ) • x = _
        rw [show A (v ij.1 - v ij.2) = A (v ij.1) - A (v ij.2) from A.toFun.map_sub _ _,
          hx, smul_sub]
        dsimp only [r, v]
        abel
      have hLoc : ‖P x‖ = loc ij := by
        rw [hx, map_sub]
        exact (dist_eq_norm _ _).symm
      have hI : (inner ℂ x (A w)).re =
          value * ‖x‖ ^ 2 + (inner ℂ x (A w - (value : ℂ) • x)).re := by
        have hn : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, hn]
        ring
      have hErr : (inner ℂ x (A w - (value : ℂ) • x)).re ≤ 2 * err ij := by
        dsimp only [err]
        calc
          _ ≤ ‖inner ℂ x (A w - (value : ℂ) • x)‖ := Complex.re_le_norm _
          _ ≤ ‖x‖ * ‖A w - (value : ℂ) • x‖ := norm_inner_le_norm _ _
          _ ≤ _ := by rw [hDiff, ← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hx2 dist_nonneg
      have h := hEnergy (x, A w) (A.mem_graph w)
      change q * ‖x‖ ^ 2 ≤ (inner ℂ x (A w)).re + C * ‖P x‖ ^ 2 at h
      rw [hI, hLoc, hDist] at h
      apply (le_div_iff₀ (sub_pos.mpr hq')).2
      linarith only [h, hErr]
    have hErr : Tendsto err atTop (𝓝 (0 : ℝ)) :=
      cauchySeq_iff_tendsto_dist_atTop_0.mp (hR.comp hφ.tendsto_atTop).cauchySeq
    have hLoc : Tendsto loc atTop (𝓝 (0 : ℝ)) :=
      cauchySeq_iff_tendsto_dist_atTop_0.mp hP.cauchySeq
    have hUpper : Tendsto (fun ij => (2 * err ij + C * loc ij ^ 2) / (q - value)) atTop (𝓝 0) := by
      simpa using ((hErr.const_mul 2).add ((hLoc.pow 2).const_mul C)).div_const (q - value)
    have hSq := squeeze_zero (fun ij => sq_nonneg (d ij)) hBound hUpper
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    simpa [d, Function.comp_def, Real.sqrt_sq dist_nonneg] using hSqrt
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hV
  exact ⟨x, φ, hφ, hx⟩

end WP.V5.Spectral.OperatorFormCore
