import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowOperators
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowPointMap
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingCompactBandMatrices

/-! The original moving compact band tests the pole and the reduced resolvent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 8000000 in
-- Comparing the actual quotient carrier and physical band needs dependent type reduction.
/-- Weak matrix continuity on the retained original band of a selected end. -/
theorem actual_original_end_window_band_matrices
    (S : Set ℝ≥0) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (L : ActualOriginalEndCutoffLevels) (O : ActualOriginalEndWindowOperators S j A B e m A₁ B₁ A₂ B₂ P L)
    (hS : IsCompact S) (hA : 0 < L.kappaInner)
    (f g : Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter)) :
    Continuous (fun s : S => inner ℂ (((O.factor s).band).adjoint f)
      (normalSourcePoleProjection literalNormalSourceFamily s.val (((O.factor s).band).adjoint g))) ∧
    Continuous (fun a : S × RightSpectralParameter => inner ℂ (((O.factor a.1).band).adjoint f)
      (normalSourceReducedResolvent literalNormalSourceFamily a.1.val a.2.val
        (((O.factor a.1).band).adjoint g))) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let μ := literalPinchingBandArea L.kappaInner L.outerOuter
  let : IsFiniteMeasure μ := by unfold μ literalPinchingBandArea; infer_instance
  let D : Set (ℝ × ℝ) := Icc L.kappaInner L.outerOuter ×ˢ Icc 0 1
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  let p := actualOriginalEndWindowPoint S j
  have hp : ContinuousOn p (univ ×ˢ D) :=
    continuousOn_actual_original_end_window_point S j L.kappaInner L.outerOuter hA
  let V (s : S) : normalSourceHilbert literalNormalSourceFamily s.val →L[ℂ] Lp ℂ 2 μ :=
    (O.factor s).band
  let U (s : S) : Set (OrbitSurface (sourceGroup s.val)) := (O.factor s).bandImage
  have hUC (s : S) : IsCompact (U s) := (O.factor s).bandCompact
  have hUP (s : S) :
      MeasurePreserving (fun x => OrbitSurface.projection (sourceGroup s.val) (p (s,x)))
        μ ((OrbitSurface.area (sourceGroup s.val)).restrict (U s)) := (O.factor s).bandPreserving
  have hV (s : S) (f : normalSourceHilbert literalNormalSourceFamily s.val) :
      V s f =ᵐ[μ] fun x => f (OrbitSurface.projection (sourceGroup s.val) (p (s,x))) :=
    (O.factor s).bandReadout f
  have hVSupport (s : S) (f : Lp ℂ 2 μ) :
      ∀ᵐ x ∂OrbitSurface.area (sourceGroup s.val), x ∉ U s → (V s).adjoint f x = 0 :=
    (O.factor s).bandAdjointSupport f
  have hVIso (s : S) : Isometry (V s).adjoint := (O.factor s).bandAdjointIsometry
  change Continuous (fun s : S => inner ℂ ((V s).adjoint f)
      (normalSourcePoleProjection literalNormalSourceFamily s.val ((V s).adjoint g))) ∧
    Continuous (fun a : S × RightSpectralParameter => inner ℂ ((V a.1).adjoint f)
      (normalSourceReducedResolvent literalNormalSourceFamily a.1.val a.2.val ((V a.1).adjoint g)))
  exact continuous_actual_original_compact_band_matrices (T := S) (X := ℝ × ℝ)
    μ D hD hD.measurableSet
    (literal_pinching_band_area_ae_mem_compact L.kappaInner L.outerOuter)
    Subtype.val continuous_subtype_val p hp (measurable_actual_original_end_window_point S j)
    U U (fun s => (hUC s).measurableSet) hUC (fun _ => subset_rfl) hUP V hV hVSupport hVIso f g

end WP.V5.Spectral.SchulzeExact
