import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedDualCanonicalQuotient
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientNaturality
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIntrinsicProjCanonicalMark

/-! The canonical dual quotient is the actual line on the original nodal
mark, over the original quotient ring of its ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance canonicalIdealLineNodeRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev I := MarkedNodeIdeal u v
private abbrev Q := IdealDualCoefficientCokernel (I u v)

private theorem originalMark_surj : Function.Surjective (originalMark u v) :=
  fun b => ⟨algebraMap B (A u v) b, (originalMark u v).commutes b⟩

private def markRingEquiv : (A u v ⧸ I u v) ≃+* B :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := originalMark u v) (originalMark_surj u v)).toRingEquiv

private theorem markRingEquiv_mk (r : A u v) :
    markRingEquiv u v (Ideal.Quotient.mk (I u v) r) = originalMark u v r :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (originalMark_surj u v) r

private def markCoefficientEquiv :
    (A u v ⧸ I u v) ≃ₗ[A u v] markedNodeCoefficientModule u v := by
  let e := markRingEquiv u v
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r x
  change e ((Ideal.Quotient.mk (I u v) r) * x) = originalMark u v r * e x
  rw [map_mul, markRingEquiv_mk]

/-- The canonical line on the original marked nodal chart, identified with
the regular module of the original marking quotient ring. -/
def markedNodeIdealCanonicalLine : Q u v ≃ₗ[A u v ⧸ I u v] A u v ⧸ I u v := by
  let e : Q u v ≃ₗ[A u v] A u v ⧸ I u v :=
    (markedNodeDualCanonicalCokernel u v).trans (markCoefficientEquiv u v).symm
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e ((Ideal.Quotient.mk (I u v) s) • x) = (Ideal.Quotient.mk (I u v) s) • e x
  rw [idealDualCoefficientCokernel_quotient_smul, e.map_smul]
  rfl

/-- The actual coefficient ring of the closed nodal mark is its original quotient ring. -/
abbrev markedNodeIdealMarkRingEquiv : (A u v ⧸ I u v) ≃+* B := markRingEquiv u v

@[simp]
theorem markedNodeIdealMarkRingEquiv_mk (r : A u v) :
    markedNodeIdealMarkRingEquiv u v (Ideal.Quotient.mk (I u v) r) = originalMark u v r :=
  markRingEquiv_mk u v r

private def markedNodeCanonicalQuotientToCoefficient : Q u v →ₛₗ[(markRingEquiv u v).toRingHom] B where
  toFun := markedNodeDualCanonicalCokernel u v
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    let y : B := markedNodeDualCanonicalCokernel u v x
    change (markedNodeDualCanonicalCokernel u v ((Ideal.Quotient.mk (I u v) s) • x) : B) =
      (markRingEquiv u v) (Ideal.Quotient.mk (I u v) s) * y
    rw [idealDualCoefficientCokernel_quotient_smul, map_smul, markRingEquiv_mk]
    rfl

/-- The actual canonical quotient of the original marked ideal picks the same section
as the explicit intrinsic nodal mark with both homogeneous coordinates equal to one. -/
theorem markedNodeCanonicalIdealProjMark_agrees :
    markedNodeIntrinsicProjCanonicalMark u v =
      Spec.map (CommRingCat.ofHom (markedNodeIdealMarkRingEquiv u v).toRingHom) ≫
        idealDualCanonicalMark (I u v) (markedNodeIdealCanonicalLine u v) := by
  let id : Module.Dual (A u v) (I u v) →ₛₗ[RingHom.id (A u v)] Module.Dual (A u v) (I u v) := LinearMap.id
  let t := markedNodeCanonicalQuotientToCoefficient u v
  have hId : Submodule.span (A u v) (Set.range id) = ⊤ := by
    have h : Function.Surjective id := fun x => ⟨x, rfl⟩
    rw [Set.range_eq_univ.mpr h, Submodule.span_univ]
  have ht : Submodule.span B (Set.range t) = ⊤ := by
    have h : Function.Surjective t := (markedNodeDualCanonicalCokernel u v).surjective
    rw [Set.range_eq_univ.mpr h, Submodule.span_univ]
  have h := intrinsicSymmetricProjQuotientSection_naturality (RingHom.id (A u v)) (markRingEquiv u v).toRingHom
    (Ideal.Quotient.mk (I u v)) (originalMark u v).toRingHom (idealDualCanonicalQuotient (I u v))
    (markedNodeIntrinsicProjLine u v) id t (idealDualCanonicalQuotient_surjective (I u v))
    (markedNodeDualCanonicalLine_surjective u v) hId ht (markedNodeIdealCanonicalLine u v) (LinearEquiv.refl B B)
    (RingHom.ext fun r => (markRingEquiv_mk u v r).symm) (by
      intro F
      change markedNodeDualCanonicalLine u v F =
        markedNodeDualCanonicalCokernel u v (idealDualCanonicalQuotient (I u v) F)
      unfold markedNodeDualCanonicalCokernel
      rw [LinearEquiv.trans_apply]
      change _ = ((markedNodeDualCanonicalLine u v).quotKerEquivOfSurjective _)
        (Submodule.Quotient.mk F)
      rw [LinearMap.quotKerEquivOfSurjective_apply_mk])
  change markedNodeIntrinsicProjCanonicalMark u v ≫ intrinsicSymmetricProjRestriction _ id hId = _ at h
  rwa [intrinsicSymmetricProjRestriction_id, Category.comp_id] at h

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
