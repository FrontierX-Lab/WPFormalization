import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Geometric reducedness detected by actual flat charts through points on each base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The literal fibre over each field is reduced if actual geometric reducedness
holds on a flat source chart through every underlying original point. -/
theorem actualGeometricallyReduced_of_pointwiseFlatCharts {X Y : Scheme.{0}}
    (f : X ⟶ Y)
    (H : ∀ x : X, ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (z : Q),
      j z = x ∧ Flat j ∧ GeometricallyReduced (j ≫ f)) :
    GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ v
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk (pullback f v)
  intro x
  obtain ⟨Q, j, z, hz, hj, hgeo⟩ := H (pullback.fst f v x)
  let h := (IsPullback.of_hasPullback f v).flip
  let h' := (IsPullback.of_hasPullback (j ≫ f) v).flip
  let g := h.lift (pullback.snd (j ≫ f) v) (pullback.fst (j ≫ f) v ≫ j)
    (by rw [h'.w, Category.assoc])
  have hCart : IsPullback (pullback.fst (j ≫ f) v) g j (pullback.fst f v) :=
    (h'.of_right' h).flip
  let : Flat g := MorphismProperty.of_isPullback (P := @Flat) hCart hj
  obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := j) (g := pullback.fst f v) z x hz
  let : GeometricallyReduced (j ≫ f) := hgeo
  let : AlgebraicGeometry.IsReduced (pullback (j ≫ f) v) :=
    GeometricallyReduced.geometrically_isReduced v _ _ (IsPullback.of_hasPullback _ _)
  have hw' : g (hCart.isoPullback.inv w) = x := by
    change (hCart.isoPullback.inv ≫ g) w = x
    rw [hCart.isoPullback_inv_snd]
    exact hw
  rw [← hw']
  exact actualReducedStalk_of_flatChart g (hCart.isoPullback.inv w)

end WP.AlgebraicGeometry
