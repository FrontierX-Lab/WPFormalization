import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkFlatQuotient
import Papers.WP.Proof.AlgebraicGeometry.LocalMarkingLineDescent

/-! Descent of the true quotient line from a flat local marked chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

private abbrev K := R ⧸ I
private abbrev Q := IdealDualCoefficientCokernel I

theorem idealDualCoefficientCokernel_finitePresentation : Module.FinitePresentation (K I) (Q I) := by
  let : Module.FinitePresentation R I := Module.finitePresentation_of_finite _ _
  obtain ⟨_, _, f, _, hf, _⟩ := Module.FinitePresentation.exists_fin' R I
  have : Module.Finite R (Module.Dual R I) :=
    Module.Finite.of_injective (f.lcomp R R) (LinearMap.lcomp_injective_of_surjective f hf)
  have : Module.Finite R (Q I) :=
    Module.Finite.of_surjective (idealDualCoefficientInclusion I).range.mkQ
      (idealDualCoefficientInclusion I).range.mkQ_surjective
  let : IsScalarTower R (K I) (Q I) :=
    IsScalarTower.of_algebraMap_smul (idealDualCoefficientCokernel_quotient_smul I)
  let : Module.Finite (K I) (Q I) := Module.Finite.of_restrictScalars_finite R (K I) (Q I)
  exact Module.finitePresentation_of_finite _ _

variable {S : Type} [CommRing S] [Algebra R S] [Module.Flat R S]

private abbrev J := I.map (algebraMap R S)
private abbrev K' := S ⧸ J (S := S) I
private abbrev Q' := IdealDualCoefficientCokernel (J (S := S) I)

/-- The canonical marking cokernel descends as a line through the actual
flat local map of the original and changed marking quotient rings. -/
def idealDualMarkingLine_localDescend [IsLocalRing (K I)] [IsLocalRing (K' (S := S) I)]
    [IsLocalHom (idealDualClosedMarkBaseMap (S := S) I)]
    (e : Q' (S := S) I ≃ₗ[K' (S := S) I] K' (S := S) I) : Q I ≃ₗ[K I] K I := by
  have : Module.FinitePresentation (K I) (Q I) := idealDualCoefficientCokernel_finitePresentation I
  have : Module.FinitePresentation R I := Module.finitePresentation_of_finite _ _
  let : Module.Flat (K I) (K' (S := S) I) := idealDualClosedMarkBaseMap_flat (S := S) I
  let : Module.FaithfullyFlat (K I) (K' (S := S) I) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact localMarkingLineOfFaithfullyFlat ((idealDualCanonicalLineQuotientBaseChange (S := S) I).trans e)

end WP.AlgebraicGeometry
