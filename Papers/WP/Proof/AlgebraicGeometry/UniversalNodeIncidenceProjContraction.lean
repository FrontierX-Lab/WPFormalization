import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjGluing
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjProper

/-! The actual contraction is the projective structure morphism of the incidence scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance incidenceProjectionOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev G := gradedIncidenceGrading u v
private abbrev variableClass (i : Fin 2) := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)

private theorem projChart_toOriginal (i : Fin 2) :
    Proj.awayι (G u v) (variableClass u v i) (gradedIncidence_variable_degreeOne u v i) Nat.zero_lt_one ≫
      markedNodeIncidenceProj_toOriginal u v = Spec.map (CommRingCat.ofHom (incidenceProjChartCoefficients u v i)) := by
  change Proj.awayι (G u v) (variableClass u v i) (gradedIncidence_variable_degreeOne u v i) Nat.zero_lt_one ≫
    (Proj.toSpecZero (G u v) ≫ Spec.map (CommRingCat.ofHom (algebraMap (A u v) (G u v 0)))) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem leftChart_toOriginal :
    leftIncidenceProjChartInclusion u v ≫ markedNodeIncidenceProj_toOriginal u v =
      Spec.map (CommRingCat.ofHom (contractLeft u v).toRingHom) := by
  rw [leftIncidenceProjChartInclusion, Category.assoc, projChart_toOriginal, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (leftIncidenceProjChart_coefficients u v))

private theorem rightChart_toOriginal :
    rightIncidenceProjChartInclusion u v ≫ markedNodeIncidenceProj_toOriginal u v =
      Spec.map (CommRingCat.ofHom (contractRight u v).toRingHom) := by
  rw [rightIncidenceProjChartInclusion, Category.assoc, projChart_toOriginal, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (rightIncidenceProjChart_coefficients u v))

/-- The glued projectivization comparison identifies the original contraction itself. -/
theorem expandedIncidenceProjIso_toOriginal :
    (expandedIncidenceProjIso u v).hom ≫ markedNodeIncidenceProj_toOriginal u v = contraction u v := by
  change expandedToIncidenceProj u v ≫ markedNodeIncidenceProj_toOriginal u v = contraction u v
  apply pushout.hom_ext (f := overlapToNodalChart v false) (g := overlapToNodalChart u true)
  · rw [← Category.assoc, expandedToIncidenceProj, pushout.inl_desc, leftChart_toOriginal]
    exact (pushout.inl_desc _ _ _).symm
  · rw [← Category.assoc, expandedToIncidenceProj, pushout.inr_desc, rightChart_toOriginal]
    exact (pushout.inr_desc _ _ _).symm

/-- The actual chart contraction is proper over arbitrary coefficient rings. -/
theorem contraction_isProper_of_incidenceProj : IsProper (contraction u v) := by
  rw [← expandedIncidenceProjIso_toOriginal]
  let : IsProper (markedNodeIncidenceProj_toOriginal u v) := markedNodeIncidenceProj_toOriginal_isProper u v
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
