import Papers.WP.Proof.AlgebraicGeometry.IdealDualMarkingLineLocalDescent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Detection of the actual marking line at the original point of a flat marked chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsNoetherianRing R] (I : Ideal R)

private abbrev J := I.map (algebraMap R S)
private abbrev K := R ⧸ I
private abbrev K' := S ⧸ J (S := S) I
private abbrev Q := IdealDualCoefficientCokernel I
private abbrev Q' := IdealDualCoefficientCokernel (J (S := S) I)

private abbrev basePoint (q : PrimeSpectrum (K' (S := S) I)) : PrimeSpectrum (K I) :=
  PrimeSpectrum.comap (idealDualClosedMarkBaseMap (S := S) I) q

/-- If the actual quotient line is trivialized on the changed affine chart, the
actual marking cokernel is a line at the original point underneath it. -/
def idealDualMarkingLine_stalkOfFlatChart (q : PrimeSpectrum (K' (S := S) I))
    (e : Q' (S := S) I ≃ₗ[K' (S := S) I] K' (S := S) I) :
    LocalizedModule (basePoint I q).asIdeal.primeCompl (Q I) ≃ₗ[
      Localization.AtPrime (basePoint I q).asIdeal] Localization.AtPrime (basePoint I q).asIdeal := by
  let p := basePoint I q
  let T := Localization.AtPrime p.asIdeal
  let U := Localization.AtPrime q.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : q.asIdeal.IsPrime := q.isPrime
  let : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let : Algebra T U := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have : IsLocalHom (algebraMap T U) := by
    rw [Localization.AtPrime.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal (algebraMap (K I) (K' (S := S) I))
      Ideal.LiesOver.over
  let : Module.Flat (K I) (K' (S := S) I) := idealDualClosedMarkBaseMap_flat (S := S) I
  let : Module.FaithfullyFlat T U := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Module.FinitePresentation R I := Module.finitePresentation_of_finite _ _
  let : Module.FinitePresentation (K I) (Q I) := idealDualCoefficientCokernel_finitePresentation I
  let c : (K' (S := S) I ⊗[K I] Q I) ≃ₗ[K' (S := S) I] K' (S := S) I :=
    (idealDualCanonicalLineQuotientBaseChange (S := S) I).trans e
  let E : U ⊗[T] (T ⊗[K I] Q I) ≃ₗ[U] U :=
    AlgebraTensorModule.cancelBaseChange (K I) T U U (Q I) ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange (K I) (K' (S := S) I) U U (Q I)).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl U U) c ≪≫ₗ
      AlgebraTensorModule.rid (K' (S := S) I) U U
  let e' : (T ⊗[K I] Q I) ≃ₗ[T] T :=
    localMarkingLineOfFaithfullyFlat (R := T) (S := U) (M := T ⊗[K I] Q I) E
  exact LocalizedModule.equivTensorProduct p.asIdeal.primeCompl (Q I) ≪≫ₗ e'

/-- This actual stalk comparison gives a principal neighbourhood on the original
closed marking scheme on which its original marking cokernel is a line. -/
theorem idealDualMarkingLine_spreadsOfFlatChart (q : PrimeSpectrum (K' (S := S) I))
    (e : Q' (S := S) I ≃ₗ[K' (S := S) I] K' (S := S) I) :
    ∃ r : K I, r ∉ (basePoint I q).asIdeal ∧
      Nonempty (LocalizedModule.Away r (Q I) ≃ₗ[Localization.Away r] Localization.Away r) := by
  let : Module.FinitePresentation (K I) (Q I) := idealDualCoefficientCokernel_finitePresentation I
  exact localizedMarkingLine_spreads (basePoint I q) (idealDualMarkingLine_stalkOfFlatChart I q e)

end WP.AlgebraicGeometry
