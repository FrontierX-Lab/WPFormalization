import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalFourierTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalChartReferenceFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedBounds

/-! A single actual compact physical observation gives a jointly
continuous and spectrally holomorphic reduced trace on any common chart. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set MeasureTheory UnitAddTorus InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta WP.Geometry.HyperbolicModel

local instance compactChartTraceHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

/-- The exact compact normalized relative trace exists for every fixed
injective physical chart cutoff. Its basis and reference shift stay
the same at each waist, including the parabolic endpoint. -/
theorem exists_actual_normal_compact_chart_trace
    (T : Set ℝ≥0) (hT : IsCompact T) (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (B M : ℝ) (M₀ : ℝ≥0) (hB : 0 ≤ B)
    (W : Set ℂ) (hW : IsOpen W) (hWS : W ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (hSupp : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ))
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ)^2)⁻¹)‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative I η z‖ ≤ M) :
    ∃ (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
      (L : T → ℂ → ℂ),
      (∀ s z, L s z = ∑' j : Fin 2 → ℤ, inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (U s ((normalSourceReducedResolvent literalNormalSourceFamily s z -
          normalSourceReferenceInverse literalNormalSourceFamily s)
          ((U s).adjoint ((mFourierBasis (d := Fin 2)) j))))) ∧
      (∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => L p.1 p.2.val) := by
  let F := literalNormalSourceFamily
  let B₀ := Real.sqrt (5 * (δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1))))
  have hUpSupp := hηW.trans (hWS.trans hUpper)
  choose U V hRead hUB hVB hFact using fun s : T =>
    actual_normal_reference_cutoff_fourier_factor F s c δ hδ B M M₀ hB hUpper hHeight
      (hInj s) η (hη.of_le (by simp)) hSupp hUpSupp hBound hCutoff
  let e := mFourierBasis (d := Fin 2)
  let L (s : T) (z : ℂ) := ∑' j : Fin 2 → ℤ,
    inner ℂ (e j) (U s ((normalSourceReducedResolvent F s z -
      normalSourceReferenceInverse F s) ((U s).adjoint (e j))))
  let S (s : T) := normalSourceReferenceInverse F s
  have hFactor (s : T) : ∃ v : normalSourceHilbert F s →L[ℂ] SquareL2,
      ‖v‖ ≤ B₀ ∧ (U s).comp (S s) = compactChartFourierSmoothing.comp v :=
    ⟨V s,hVB s,hFact s⟩
  have hS (s : T) : (S s).adjoint = S s := (normalSourceReferenceInverse_spec F s).1.adjoint_eq
  obtain ⟨b,hb,hLoc⟩ := affine_chart_resolvent_shared_diagonal_bound S U B₀ hS hFactor
  refine ⟨U,L,fun _ _ => rfl,?_,?_⟩
  · intro s
    apply actual_normal_reduced_chart_trace_analyticOnNhd F s (U s)
    exact hb.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => hLoc j s)
  · apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
      ((rightHalfPlane_isOpen _).mem_nhds p.2.property)
    let Z : Set RightSpectralParameter := {z | z.val ∈ Metric.closedBall p.2.val (r/2)}
    have hSub : Metric.closedBall p.2.val (r/2) ⊆ rightHalfPlane (1 / 2) := by
      intro z hz
      exact hR (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr)))
    have hZIm : Subtype.val '' Z = Metric.closedBall p.2.val (r/2) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z,hSub hz⟩,hz,rfl⟩
    have hZ : IsCompact Z := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (by rw [hZIm]; exact isCompact_closedBall _ _)
    obtain ⟨C,hC,hM⟩ := exists_norm_bound_normal_source_reduced_middle F T Z hT hZ
    let D : Set (T × RightSpectralParameter) := Prod.snd ⁻¹' Z
    have hD : D ∈ 𝓝 p := by
      have hNear : (fun w : T × RightSpectralParameter => w.2.val) ⁻¹'
          Metric.ball p.2.val (r/2) ∈ 𝓝 p :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ (half_pos hr))
      exact mem_of_superset hNear (fun x hx => Metric.ball_subset_closedBall hx)
    have hL : ContinuousOn (fun q : T × RightSpectralParameter => L q.1 q.2.val) D :=
      continuousOn_actual_normal_reduced_fourier_chart_trace T c δ B hδ W hW hWS
        hUpper hHeight hInj η hη hηc hηW U hRead D B₀ C hC
        (fun q hq => hM q.1 q.1.property q.2 hq) hFactor
    exact (hL p (mem_of_mem_nhds hD)).continuousAt hD

end WP.V5.Spectral.SchulzeExact
