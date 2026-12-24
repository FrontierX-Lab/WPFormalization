import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjScalarChange
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.FiniteType

/-! Properness over the changed coefficient ring of the actual graded incidence projectivization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra

universe w

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type w} [CommRing B] (u v : B)

local instance scalarProperOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev G := gradedIncidenceGrading u v

local instance : CommRing (Q u v) := Ideal.Quotient.commRing (gradedIncidenceIdeal u v)
local instance : GradedAlgebra (G u v) := gradedIncidenceQuotientGradedAlgebra u v

private def originalDegreeZeroEquiv : A u v ≃ₐ[A u v] G u v 0 :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) (gradedIncidence_degreeZero_bijective u v)

private def originalAugmentation : Q u v →ₐ[A u v] A u v where
  __ := (originalDegreeZeroEquiv u v).symm.toRingHom.comp (GradedRing.projZeroRingHom' (G u v))
  commutes' a := by
    change (originalDegreeZeroEquiv u v).symm
      (GradedRing.projZeroRingHom' (G u v) ((originalDegreeZeroEquiv u v a : G u v 0).val)) =
        algebraMap (A u v) (A u v) a
    rw [GradedRing.projZeroRingHom'_apply_coe, AlgEquiv.symm_apply_apply, Algebra.algebraMap_self, RingHom.id_apply]

variable (S : Type w) [CommRing S] [Algebra (A u v) S]

private abbrev Q' := ExtendedGradedIncidenceAlgebra u v S
private abbrev G' := extendedGradedIncidenceGrading u v S

local instance : GradedAlgebra (G' u v S) := extendedGradedIncidenceQuotientGradedAlgebra u v S

private def changedAugmentation : Q' u v S →ₐ[S] S :=
  (AlgHom.liftEquiv (A u v) S (Q u v) S ((Algebra.ofId (A u v) S).comp (originalAugmentation u v))).comp
    (gradedIncidenceAlgebraScalarChange u v S).symm.toAlgHom

/-- The changed scalar ring is exactly the degree-zero component of the actual changed incidence algebra. -/
theorem extendedGradedIncidence_degreeZero_bijective :
    Function.Bijective (algebraMap S (G' u v S 0)) := by
  constructor
  · intro a b h
    have h' := congrArg (fun z : G' u v S 0 => changedAugmentation u v S z.val) h
    change changedAugmentation u v S (algebraMap S (Q' u v S) a) =
      changedAugmentation u v S (algebraMap S (Q' u v S) b) at h'
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h'
  · intro a
    obtain ⟨p, hp, ha⟩ := a.property
    have hp0 : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hp
    have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.C (p.coeff 0)) = a.val
    exact (congrArg (Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S)) hpC.symm).trans ha

/-- The canonical projective structure map to the spectrum of the changed coefficient ring. -/
def extendedMarkedNodeIncidenceProj_toBase : extendedMarkedNodeIncidenceProj u v S ⟶ Spec (CommRingCat.of S) :=
  Proj.toSpecZero (G' u v S) ≫
    (Scheme.Spec.mapIso (RingEquiv.ofBijective (algebraMap S (G' u v S 0))
      (extendedGradedIncidence_degreeZero_bijective u v S)).toCommRingCatIso.op).hom

/-- The changed projectivization is proper over the actual changed chart. -/
theorem extendedMarkedNodeIncidenceProj_toBase_isProper : IsProper (extendedMarkedNodeIncidenceProj_toBase u v S) := by
  let : Algebra.FiniteType (G' u v S 0) (Q' u v S) := by
    apply RingHom.finiteType_algebraMap.mp
    have h : ((algebraMap (G' u v S 0) (Q' u v S)).comp (algebraMap S (G' u v S 0))).FiniteType := by
      change (algebraMap S (Q' u v S)).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact RingHom.FiniteType.of_comp_finiteType h
  let : IsProper (Proj.toSpecZero (G' u v S)) := inferInstance
  unfold extendedMarkedNodeIncidenceProj_toBase
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
