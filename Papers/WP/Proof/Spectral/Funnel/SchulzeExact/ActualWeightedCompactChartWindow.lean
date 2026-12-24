import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalWeightedChartTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedBounds
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalChartReferenceFactor

/-! The actual physical square gives a joint analytic relative trace
for any measured weight moving continuously in operator norm. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

local instance chartWindowHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem continuous_actual_weighted_compact_chart_window
    (T : Set ℝ≥0) (hT : IsCompact T)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (X : T → SquareL2 →L[ℂ] SquareL2) (hX : Continuous X)
    (M : ℝ)
    (hFactor : ∀ s : T, ∃ V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2,
      ‖V‖ ≤ M ∧ (U s).comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
        compactChartFourierSmoothing.comp V)
    (hEntries : ∀ i j : Fin 2 → ℤ,
      Continuous (fun p : T × RightSpectralParameter => inner ℂ ((mFourierBasis (d := Fin 2)) i)
        (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) j)))))) :
    Continuous (fun p : T × RightSpectralParameter => ∑' i : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) i)
        (X p.1 (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) i)))))) := by
  apply continuous_iff_continuousAt.mpr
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
  obtain ⟨C,hC,hM⟩ :=
    exists_norm_bound_normal_source_reduced_middle literalNormalSourceFamily T Z hT hZ
  let D : Set (T × RightSpectralParameter) := Prod.snd ⁻¹' Z
  have hD : D ∈ 𝓝 p := by
    have hNear : (fun w : T × RightSpectralParameter => w.2.val) ⁻¹'
        Metric.ball p.2.val (r/2) ∈ 𝓝 p :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hr))
    exact mem_of_superset hNear (fun x hx => Metric.ball_subset_closedBall hx)
  have hL := continuousOn_actual_normal_weighted_compact_chart_trace T U X hX D M C hC
    (fun q hq => hM q.1 q.1.property q.2 hq) hFactor hEntries
  exact (hL p (mem_of_mem_nhds hD)).continuousAt hD

set_option maxHeartbeats 900000 in
-- The exact physical Fourier cutoff acts between dependent quotient spaces.
/-- On a fixed compact waist window, a smooth original square cutoff
and the moving measured weight yield the literal weighted Fourier trace.
The chart observation and its exact negative-resolvent factor are returned
for the real diagonal calculation. -/
theorem exists_actual_weighted_compact_chart_window_trace
    (T : Set ℝ≥0) (hT : IsCompact T) (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (B M : ℝ) (M₀ : ℝ≥0) (hB : 0 ≤ B)
    (O : Set ℂ) (hO : IsOpen O) (hOS : O ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hSupp : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ))
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ)^2)⁻¹)‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative Complex.I η z‖ ≤ M)
    (X : T → SquareL2 →L[ℂ] SquareL2) (hX : Continuous X) :
    ∃ (U V : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
      (L : T → ℂ → ℂ),
      (let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
       ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
         U s u =ᵐ[squareTorusMeasure] fun a => η (p a) *
           u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p a)))) ∧
      (∀ s, (U s).comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
        compactChartFourierSmoothing.comp (V s)) ∧
      (∀ s z, L s z = ∑' j : Fin 2 → ℤ, inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (X s (U s ((normalSourceReducedResolvent literalNormalSourceFamily s z -
          normalSourceReferenceInverse literalNormalSourceFamily s)
          ((U s).adjoint ((mFourierBasis (d := Fin 2)) j)))))) ∧
      (∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => L p.1 p.2.val) := by
  let F := literalNormalSourceFamily
  let B₀ := Real.sqrt (5 * (δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1))))
  have hUpSupp := hηO.trans (hOS.trans hUpper)
  choose U V hRead hBoundU hBoundV hFact using fun s : T =>
    actual_normal_reference_cutoff_fourier_factor F s c δ hδ B M M₀ hB hUpper hHeight
      (hInj s) η (hη.of_le (by simp)) hSupp hUpSupp hBound hCutoff
  let e := mFourierBasis (d := Fin 2)
  let L (s : T) (z : ℂ) := ∑' j : Fin 2 → ℤ, inner ℂ (e j)
    (X s (U s ((normalSourceReducedResolvent F s z -
      normalSourceReferenceInverse F s) ((U s).adjoint (e j)))))
  have hFactor (s : T) : ∃ v : normalSourceHilbert F s →L[ℂ] SquareL2,
      ‖v‖ ≤ B₀ ∧ (U s).comp (normalSourceReferenceInverse F s) =
        compactChartFourierSmoothing.comp v :=
    ⟨V s,hBoundV s,hFact s⟩
  have hEntries := continuous_actual_normal_reduced_fourier_chart_matrix T c δ B hδ O hO hOS
    hUpper hHeight hInj η hη hηc hηO U hRead
  refine ⟨U,V,L,hRead,hFact,fun _ _ => rfl,?_,?_⟩
  · exact fun s => actual_normal_weighted_compact_chart_trace_analyticOnNhd F s (U s) (V s)
      (X s) (hFact s)
  · exact continuous_actual_weighted_compact_chart_window T hT U X hX B₀ hFactor hEntries

end WP.V5.Spectral.SchulzeExact
