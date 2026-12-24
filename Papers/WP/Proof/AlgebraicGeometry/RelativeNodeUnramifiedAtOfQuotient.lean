import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeUnramifiedFibre
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Actual unramifiedness of the fibre coordinate chart lifts at its literal prime of the original algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra IsLocalRing TensorProduct

namespace WP.AlgebraicGeometry

/-- A formally unramified actual quotient detects original unramifiedness at every point above that closed fibre. -/
theorem relativeNodeIsUnramifiedAt_of_quotient {P B : Type*} [CommRing P] [CommRing B]
    [Algebra P B] [FiniteType P B] (I : Ideal P) (q : Ideal B) [q.IsPrime]
    (hq : I.map (algebraMap P B) ≤ q)
    [FormallyUnramified P (B ⧸ I.map (algebraMap P B))] :
    IsUnramifiedAt P q := by
  let L := Localization.AtPrime q
  let J := I.map (algebraMap P B)
  let J' := J.map (algebraMap B L)
  let J₀ := I.map (algebraMap P L)
  let Q := B ⧸ J
  let T := L ⧸ J'
  let S := L ⧸ J₀
  have hEq : J' = J₀ := by
    change (I.map (algebraMap P B)).map (algebraMap B L) = I.map (algebraMap P L)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq P B L]
  let : Algebra Q T := Ideal.Quotient.algebraQuotientMapQuotient (p := J)
  let : IsScalarTower P Q T := IsScalarTower.of_algebraMap_eq (R := P) (S := Q) (A := T) fun r => by
    change Ideal.Quotient.mk J' (algebraMap P L r) =
      Ideal.Quotient.mk J' (algebraMap B L (algebraMap P B r))
    rw [IsScalarTower.algebraMap_apply P B L]
  let M := Algebra.algebraMapSubmonoid Q q.primeCompl
  let : IsLocalization M T := inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ J) q.primeCompl) (Localization.AtPrime q ⧸ J'))
  let : FormallyUnramified Q T := FormallyUnramified.of_isLocalization M
  let : FormallyUnramified P T := FormallyUnramified.comp P Q T
  let : FormallyUnramified P S := FormallyUnramified.of_equiv (Ideal.quotientEquivAlgOfEq P hEq)
  let PI := P ⧸ I
  let : Algebra PI S := Ideal.Quotient.algebraQuotientMapQuotient (p := I)
  let : IsScalarTower P PI S := IsScalarTower.of_algebraMap_eq (R := P) (S := PI) (A := S) fun r => rfl
  let : FormallyUnramified PI S := FormallyUnramified.of_restrictScalars P PI S
  let : FormallyUnramified PI (PI ⊗[P] L) :=
    FormallyUnramified.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor L I)
  have hMax : J₀ ≤ maximalIdeal L := by
    rw [← hEq, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hq
  exact relativeNodeFormallyUnramified_of_tensorFibre P L I hMax

end WP.AlgebraicGeometry
