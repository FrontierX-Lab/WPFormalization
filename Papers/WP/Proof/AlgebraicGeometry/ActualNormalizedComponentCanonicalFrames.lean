import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizationSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing

/-! Each actual normalized component supplies an original prestable
field-fibre model and its own actual canonical frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev A := actualReducedCurveComponent (e j)
private abbrev N := actualIntegralSchemeNormalization (A e j)
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev v := actualIntegralSchemeNormalizationMap (A e j)
private abbrev r := v e j ≫ i e j ≫ q

omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem normalizedComponent_proper : IsProper (r q e j) := by
  let _ : IsFinite (v e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  infer_instance

omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem originalComponent_range : Set.range (i e j) = (e j).val := by
  change Set.range (actualReducedCurveComponentι (e j)) = _
  rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
  rfl

set_option maxHeartbeats 1900000 in
-- Read native fibre cohomology, constants, and smoothness on the same original normalization.
/-- The true normalized component has a genuine field-fibre model
with the genus of its actual native structure-sheaf H¹. -/
theorem actualNormalizedComponentPrestableFieldFibre (hNodal : AtWorstNodal q) :
    PrestableFieldFibre (r q e j) (Module.finrank K (nativeStructureCohomology (r q e j) 1)) := by
  have hIrr : Set.range (i e j) ∈ irreducibleComponents X :=
    (originalComponent_range e j).symm ▸ (e j).property
  have hA := actualNodal_closedComponent_dimension_eq_one q hNodal (i e j) hIrr
  have hN := actualIntegralCurveNormalization_dimension_eq_one (i e j ≫ q) hA
  let _ : IsProper (r q e j) := normalizedComponent_proper q e j
  let _ : SmoothOfRelativeDimension 1 (r q e j) :=
    actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  exact
    { proper := inferInstance
      dimension := hN
      constants := actualProperConnectedReduced_groundConstants_bijective (r q e j)
      finiteH1 := actualProperIntegralCurve_nativeH1_finite (r q e j) hN
      genus := rfl
      nodal := atWorstNodal_of_smooth (r q e j) }

set_option maxHeartbeats 1900000 in
-- Every geometric base change of an actual smooth normalized component is still smooth.
/-- The original relative canonical module frames on the same smooth
normalized component, parametrized by its actual points. -/
def actualNormalizedComponentCanonicalModuleFrame (hNodal : AtWorstNodal q) (x : N e j) :
    ActualRelativeCanonicalModuleFrame (r q e j) x := by
  let _ : IsProper (r q e j) := normalizedComponent_proper q e j
  let _ : SmoothOfRelativeDimension 1 (r q e j) :=
    actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  apply actualRelativeCanonicalModuleFrameChoice_arbitraryBase (r q e j) _ x
  intro L _ a
  let _ : SmoothOfRelativeDimension 1 (pullback.snd (r q e j) a) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback (r q e j) a) inferInstance
  exact atWorstNodal_of_smooth (pullback.snd (r q e j) a)

end WP.AlgebraicGeometry.MarkedCurves
