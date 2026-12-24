import Papers.WP.Proof.AlgebraicGeometry.IdealDualMarkingLineStalk

/-! Rank-one on the original principal marking neighbourhood as an actual quotient module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (r : R)
  [IsLocalization.Away r S]

private abbrev J := I.map (algebraMap R S)
private abbrev K := R ⧸ I
private abbrev K' := S ⧸ J (S := S) I
private abbrev Q := IdealDualCoefficientCokernel I
private abbrev Q' := IdealDualCoefficientCokernel (J (S := S) I)

private abbrev d := Ideal.Quotient.mk I r

/-- Restricting the original curve to a principal open restricts its actual closed
marking quotient to the corresponding principal open. -/
theorem idealDualClosedMarkQuotient_isLocalization :
    IsLocalization.Away (d I r) (K' (S := S) I) := by
  change IsLocalization (Submonoid.powers (Ideal.Quotient.mk I r)) (K' (S := S) I)
  have he : IsLocalization (Algebra.algebraMapSubmonoid (K I) (Submonoid.powers r)) (K I ⊗[R] S) :=
    inferInstance
  have h := IsLocalization.isLocalization_of_algEquiv (Algebra.algebraMapSubmonoid (K I) (Submonoid.powers r))
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm
  have hd : algebraMap R (K I) r = Ideal.Quotient.mk I r := rfl
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers, hd] using h

/-- A line on a principal neighbourhood in the true original closed marking
is the canonical quotient line for the ideal on the corresponding original curve chart. -/
def idealDualCanonicalLine_principalChart [Module.FinitePresentation R I]
    (e : LocalizedModule.Away (d I r) (Q I) ≃ₗ[Localization.Away (d I r)] Localization.Away (d I r)) :
    Q' (S := S) I ≃ₗ[K' (S := S) I] K' (S := S) I := by
  let T := Localization.Away (d I r)
  let L := K' (S := S) I
  let : IsLocalization.Away (d I r) L := idealDualClosedMarkQuotient_isLocalization (S := S) I r
  let t := IsLocalization.algEquiv (Submonoid.powers (d I r)) T L
  let : Algebra T L := t.toRingHom.toAlgebra
  let : IsScalarTower (K I) T L := IsScalarTower.of_algebraMap_eq fun a => (t.commutes a).symm
  let : Module.Flat R S := IsLocalization.flat S (Submonoid.powers r)
  let f : T ⊗[K I] Q I ≃ₗ[T] T :=
    (LocalizedModule.equivTensorProduct (Submonoid.powers (d I r)) (Q I)).symm ≪≫ₗ e
  exact (idealDualCanonicalLineQuotientBaseChange (S := S) I).symm ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange (K I) T L L (Q I)).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl L L) f ≪≫ₗ AlgebraTensorModule.rid T L L

end WP.AlgebraicGeometry
