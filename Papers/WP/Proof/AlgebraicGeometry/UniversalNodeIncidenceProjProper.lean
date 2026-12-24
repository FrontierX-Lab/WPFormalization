import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProj
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.FiniteType

/-! Properness of the actual marked-node projectivization over every original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance properIncidenceOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev G := gradedIncidenceGrading u v

local instance properIncidenceQuotientCommRing : CommRing (Q u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

local instance properIncidenceGradedAlgebra : GradedAlgebra (G u v) :=
  gradedIncidenceQuotientGradedAlgebra u v

/-- The original incidence projectivization is proper over the original marked nodal chart. -/
theorem markedNodeIncidenceProj_toOriginal_isProper : IsProper (markedNodeIncidenceProj_toOriginal u v) := by
  let : Algebra.FiniteType (G u v 0) (Q u v) := by
    apply RingHom.finiteType_algebraMap.mp
    have h : ((algebraMap (G u v 0) (Q u v)).comp (algebraMap (A u v) (G u v 0))).FiniteType := by
      change (algebraMap (A u v) (Q u v)).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact RingHom.FiniteType.of_comp_finiteType h
  let : IsProper (Proj.toSpecZero (G u v)) := inferInstance
  let i : Spec (CommRingCat.of (G u v 0)) ≅ Spec (CommRingCat.of (A u v)) :=
    Scheme.Spec.mapIso (RingEquiv.ofBijective (algebraMap (A u v) (G u v 0))
      (gradedIncidence_degreeZero_bijective u v)).toCommRingCatIso.op
  change IsProper (Proj.toSpecZero (G u v) ≫ i.hom)
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
