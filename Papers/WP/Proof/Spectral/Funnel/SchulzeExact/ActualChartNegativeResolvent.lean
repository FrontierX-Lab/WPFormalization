import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactGraphFourierReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralChartCutoffOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.DenseCompactFourierReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventBridge
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! The original shifted inverse restricted to a fixed literal chart
factors through the true period-cell Hilbert–Schmidt smoothing. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff MatrixGroups UpperHalfPlane NNReal ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel WP.V5.Stage1.CriticalTrials

local instance actualShiftedChartHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

/-- With the true inverse of `Δ + 1`, one fixed physical compact cutoff
has a bounded elliptic companion and an exact smoothing factor. The
companion bound depends only on the physical square and cutoff. -/
theorem actual_shifted_resolvent_chart_fourier_factor (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (R : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ) (hR : ‖R‖ ≤ 1)
    (hRight : ∀ y, ∃ hy : R y ∈ (ActualOperator.laplacian Γ hG).domain,
      ActualOperator.laplacian Γ hG ⟨R y,hy⟩ + R y = y)
    (hLeft : ∀ u : (ActualOperator.laplacian Γ hG).domain,
      R (ActualOperator.laplacian Γ hG u + (u : ActualPDE.L2Space Γ)) = (u : ActualPDE.L2Space Γ))
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B M : ℝ) (M₀ : ℝ≥0) (hB : 0 ≤ B)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ 2 η)
    (hSupp : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hUpSupp : tsupport η ⊆ ActualPDE.upperHalfPlaneSet)
    (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ))
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ) ^ 2)⁻¹)‖ ≤ M ∧
        ‖(2 * k) * chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2 * k) * chartDirectionalDerivative I η z‖ ≤ M) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    ∃ U V : ActualPDE.L2Space Γ →L[ℂ] SquareL2,
      (∀ u : ActualPDE.L2Space Γ, U u =ᵐ[squareTorusMeasure] fun t => η (p t) * u (q (p t))) ∧
      ‖U‖ ≤ δ⁻¹ * (M₀ : ℝ) * B ∧
      ‖V‖ ≤ Real.sqrt (5 * (δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1)))) ∧
      U.comp R = compactChartFourierSmoothing.comp V := by
  let L := ActualOperator.laplacian Γ hG
  let H := ActualPDE.L2Space Γ
  let P := ActualOperator.compactCoreGraph Γ
  let e : P →ₗ[ℂ] H := ((LinearMap.snd ℂ H H) + LinearMap.fst ℂ H H).comp P.subtype
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let E := δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1))
  let C := Real.sqrt (5 * E)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hC₂ : C ^ 2 = 5 * E := Real.sq_sqrt (by positivity)
  obtain ⟨hComp,U,hUNorm,hU⟩ := literal_chart_cutoff_operator Γ c δ hδ B M₀ hB hUpper hHeight
    hInj η hη.continuous.measurable hBound
  have hRight' (y : H) : ∃ hy : R y ∈ L.domain, L ⟨R y,hy⟩ - (-1 : ℂ) • R y = y := by
    obtain ⟨hy,hEq⟩ := hRight y
    exact ⟨hy,by simpa only [neg_smul,one_smul,sub_neg_eq_add] using hEq⟩
  have hDense : DenseRange e := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    obtain ⟨x,hx,_,hY⟩ := actual_resolvent_compact_graph_approximation Γ hG (-1) R hRight' y ε hε
    refine ⟨⟨x,hx⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    change ‖x.2 + x.1 - y‖ < ε
    simpa only [neg_smul,one_smul,sub_neg_eq_add] using hY
  have hReader (x : P) : ∃ v : SquareL2, ‖v‖ ≤ C * ‖e x‖ ∧
      ∀ i, (mFourierBasis (d := Fin 2)).repr v i =
        (1 + (i 0 : ℂ) ^ 2 + (i 1 : ℂ) ^ 2) *
          (mFourierBasis (d := Fin 2)).repr ((U.comp R) (e x)) i := by
    have hGraph : x.val ∈ L.graph := ActualOperator.compactGraph_le_laplacian_graph Γ hG x.property
    obtain ⟨a,hFirst,hSecond⟩ := L.mem_graph_iff.mp hGraph
    have hInv : R (e x) = x.val.1 := by
      change R (x.val.2 + x.val.1) = x.val.1
      rw [← hFirst,← hSecond,hLeft]
    have hNorm₁ : ‖x.val.1‖ ≤ ‖e x‖ := by
      rw [← hInv]
      exact (R.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg (e x)))
    have hNorm₂ : ‖x.val.2‖ ≤ 2 * ‖e x‖ := by
      calc
        _ = ‖e x - x.val.1‖ := by
          change ‖x.val.2‖ = ‖x.val.2 + x.val.1 - x.val.1‖
          rw [add_sub_cancel_right]
        _ ≤ ‖e x‖ + ‖x.val.1‖ := norm_sub_le _ _
        _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl hNorm₁
    obtain ⟨u,v,hu,hv,_,hΔ,huEq,hvEq⟩ := (compactCoreGraph_mem_iff Γ x.val).mp x.property
    obtain ⟨u',v',hu',_,hSymbol,hEst⟩ := actual_smooth_graph_compact_fourier_readouts Γ c δ hδ
      B M hB hUpper hHeight hInj u v hu hv hΔ η hη hSupp hUpSupp hCutoff
    have hChart (z : ℂ) : (η * ActualPDE.zeroExtendedLift Γ u) z = η z * u (q z) := by
      by_cases hz : 0 < z.im
      · simp [Pi.mul_apply,ActualPDE.zeroExtendedLift,q,UpperHalfPlane.ofComplex_apply_of_im_pos hz,hz]
      · have hZero : η z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hUpSupp hs))
        simp [Pi.mul_apply,hZero]
    have hReadEq : (U.comp R) (e x) = u' := by
      apply Lp.ext
      change U (R (e x)) =ᵐ[squareTorusMeasure] u'
      rw [hInv,← huEq]
      have hpull := hComp.ae hu.2.coeFn_toLp
      filter_upwards [hU (hu.2.toLp u),hu',hpull] with t ht hCut ht'
      rw [ht,hCut]
      change η (p t) * hu.2.toLp u (q (p t)) = (η * ActualPDE.zeroExtendedLift Γ u) (p t)
      rw [hChart]
      exact congrArg (fun w : ℂ => η (p t) * w) ht'
    refine ⟨v',?_,?_⟩
    · apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
      have hNorm := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hNorm₁ 2)
        (pow_le_pow_left₀ (norm_nonneg _) hNorm₂ 2)
      calc
        _ ≤ E * (‖x.val.1‖ ^ 2 + ‖x.val.2‖ ^ 2) := by
          simpa only [E, mul_assoc, huEq, hvEq] using hEst
        _ ≤ E * (‖e x‖ ^ 2 + (2 * ‖e x‖) ^ 2) := mul_le_mul_of_nonneg_left hNorm hE
        _ = (5 * E) * ‖e x‖ ^ 2 := by ring
        _ = _ := by rw [← hC₂, mul_pow]
    · rw [hReadEq]
      exact hSymbol
  obtain ⟨V,hV,hFactor⟩ := compact_fourier_cutoff_factor_of_dense_core e hDense (U.comp R) C hC hReader
  exact ⟨U,V,hU,hUNorm,hV,hFactor⟩

end WP.V5.Spectral.SchulzeExact
