import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCompactGraphBound

/-! On each original compact chart, the actual smooth graph supplies two
genuine measured torus readouts with the exact smoothing relation. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

local instance actualCompactGraphHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem smooth_cutoff_zero_lift (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (η : ℂ → ℂ) (hη : ContDiff ℝ 2 η) (hSupp : tsupport η ⊆ ActualPDE.upperHalfPlaneSet) :
    ContDiff ℝ 2 (η * ActualPDE.zeroExtendedLift Γ u) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ActualPDE.upperHalfPlaneSet
  · have hUp : IsOpen ActualPDE.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
    exact hη.contDiffAt.mul (((hu.1 z hz).contDiffAt (hUp.mem_nhds hz)).of_le (by simp))
  · have hZero : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hSupp h))
    have hCut : (η * ActualPDE.zeroExtendedLift Γ u) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hZero] with w hw
      simp [Pi.mul_apply,hw]
    exact contDiffAt_const.congr_of_eventuallyEq hCut

private theorem cutoff_affine_symbol (f : ℂ → ℂ) (hF : ContDiff ℝ 2 f)
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hSupp : tsupport f ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (n : Fin 2 → ℤ) :
    let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
    let F (z : ℂ) := f z + k * Laplacian.laplacian f z
    squareFourierCoeff (F ∘ affinePhysicalSquare c δ) n =
      (1 + (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) * squareFourierCoeff (f ∘ affinePhysicalSquare c δ) n := by
  let p := affinePhysicalSquare c δ
  have hInj := affinePhysicalSquare_injective c δ hδ
  have hN (x : ℝ × ℝ) (hx : x ∉ Ioo 0 1 ×ˢ Ioo 0 1) : p x ∉ tsupport f := by
    intro hs
    obtain ⟨y,hy,hEq⟩ := hSupp hs
    exact hx (hInj hEq ▸ hy)
  have hF₀ (x : ℝ × ℝ) (hx : x ∉ Ioo 0 1 ×ˢ Ioo 0 1) : f (p x) = 0 :=
    image_eq_zero_of_notMem_tsupport (hN x hx)
  have hD₀ (a : ℂ) (x : ℝ × ℝ) (hx : x ∉ Ioo 0 1 ×ˢ Ioo 0 1) :
      chartDirectionalDerivative a f (p x) = 0 := by
    rw [chartDirectionalDerivative,fderiv_of_notMem_tsupport ℝ (hN x hx),ContinuousLinearMap.zero_apply]
  have hF₁ (t : ℝ) : f (p (1,t)) = f (p (0,t)) := by
    rw [hF₀ (1,t) (by simp),hF₀ (0,t) (by simp)]
  have hF₂ (t : ℝ) : f (p (t,1)) = f (p (t,0)) := by
    rw [hF₀ (t,1) (by simp),hF₀ (t,0) (by simp)]
  have hD₁ (t : ℝ) : chartDirectionalDerivative 1 f (p (1,t)) =
      chartDirectionalDerivative 1 f (p (0,t)) := by
    rw [hD₀ 1 (1,t) (by simp),hD₀ 1 (0,t) (by simp)]
  have hD₂ (t : ℝ) : chartDirectionalDerivative I f (p (t,1)) =
      chartDirectionalDerivative I f (p (t,0)) := by
    rw [hD₀ I (t,1) (by simp),hD₀ I (t,0) (by simp)]
  have h := affine_physical_square_fourier_symbol f hF c δ hF₁ hF₂ hD₁ hD₂ n
  have hRealMul (a : ℝ) (w : ℂ) : a • w = (a : ℂ) * w := Algebra.smul_def a w
  simpa only [Function.comp_def,hRealMul,mul_assoc] using h

/-- For any genuine original smooth pair, the cutoff and its exact
elliptic companion are the measured torus vectors with the true symbol.
The elliptic bound uses only the chosen fixed cutoff and chart constants. -/
theorem actual_smooth_graph_compact_fourier_readouts (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (B M : ℝ) (hB : 0 ≤ B) (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (η : ℂ → ℂ) (hη : ContDiff ℝ 2 η)
    (hSupp : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hUpSupp : tsupport η ⊆ ActualPDE.upperHalfPlaneSet)
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ) ^ 2)⁻¹)‖ ≤ M ∧
        ‖(2 * k) * chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2 * k) * chartDirectionalDerivative I η z‖ ≤ M) :
    let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
    let f := η * ActualPDE.zeroExtendedLift Γ u
    let g (z : ℂ) := f z + k * Laplacian.laplacian f z
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    ∃ U V : Lp ℂ 2 squareTorusMeasure, U =ᵐ[squareTorusMeasure] f ∘ p ∧
      V =ᵐ[squareTorusMeasure] g ∘ p ∧
      (∀ n, (mFourierBasis (d := Fin 2)).repr V n =
        (1 + (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) * (mFourierBasis (d := Fin 2)).repr U n) ∧
      ‖V‖ ^ 2 ≤ δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1) *
        (‖hu.2.toLp u‖ ^ 2 + ‖hv.toLp v‖ ^ 2)) := by
  let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
  let f := η * ActualPDE.zeroExtendedLift Γ u
  let g (z : ℂ) := f z + k * Laplacian.laplacian f z
  let p := affinePhysicalSquare c δ
  let K := physicalHalfOpenSquare c δ
  have hK := measurableSet_physicalHalfOpenSquare c δ hδ
  have hF : ContDiff ℝ 2 f := smooth_cutoff_zero_lift Γ u hu η hη hUpSupp
  have hG : Continuous g := hF.continuous.add (continuous_const.mul (continuous_chart_laplacian hF))
  have hgMeas : AEStronglyMeasurable g (volume.restrict K) := hG.aestronglyMeasurable
  obtain ⟨hg,hBound⟩ := literal_cutoff_elliptic_graph_bound Γ hK B M hB hUpper hHeight hInj
    u v hu hv hΔ η hη.contDiffOn k hCutoff hgMeas
  have hP : Continuous p := by
    unfold p affinePhysicalSquare
    fun_prop
  have hKBound : IsCompact (p '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hP
  have hSub : K ⊆ p '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFin : (volume : Measure ℂ) K < (⊤ : ℝ≥0∞) := (measure_mono hSub).trans_lt hKBound.measure_lt_top
  let : IsFiniteMeasure (volume.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨A,hA⟩ := hKBound.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hf : MemLp f 2 (volume.restrict K) := by
    apply MemLp.of_bound hF.continuous.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem hK] with z hz
    exact hA z (hSub hz)
  obtain ⟨hU,_⟩ := affine_physical_square_l2_norm c δ hδ f hf
  obtain ⟨hV,hVNorm⟩ := affine_physical_square_l2_norm c δ hδ g hg
  obtain ⟨hTorU,_,hUSym⟩ := compact_torus_square_l2_readout (f ∘ p) hU
  obtain ⟨hTorV,hVNorm',hVSym⟩ := compact_torus_square_l2_readout (g ∘ p) hV
  refine ⟨hTorU.toLp _,hTorV.toLp _,hTorU.coeFn_toLp,hTorV.coeFn_toLp,?_,?_⟩
  · intro n
    rw [hVSym,hUSym]
    exact cutoff_affine_symbol f hF c δ hδ (tsupport_mul_subset_left.trans hSupp) n
  · rw [hVNorm',hVNorm,mul_pow]
    exact mul_le_mul_of_nonneg_left hBound (sq_nonneg _)

end WP.V5.Spectral.SchulzeExact
