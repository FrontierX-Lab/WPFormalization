import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-! Finite coefficient systems at an actual affine residue field lift to one principal neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]

/-- The map to the residue field at the prime, from a principal neighborhood containing it. -/
def principalToPrimeResidue (r : I.primeCompl) : Localization.Away r.val →+* I.ResidueField :=
  IsLocalization.Away.lift r.val (g := algebraMap R I.ResidueField)
    (isUnit_iff_ne_zero.mpr (fun h => r.property (Ideal.algebraMap_residueField_eq_zero.mp h)))

@[simp]
theorem principalToPrimeResidue_coeff (r : I.primeCompl) (a : R) :
    principalToPrimeResidue I r (algebraMap R (Localization.Away r.val) a) = algebraMap R I.ResidueField a :=
  IsLocalization.Away.lift_eq _ _ _

private theorem fraction_representation (c : I.ResidueField) :
    ∃ (a : R) (b : I.primeCompl), c * algebraMap R I.ResidueField b.val = algebraMap R I.ResidueField a := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ I)) c
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b.val
  have hb : b' ∉ I := by
    intro hb
    exact (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (hb' ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  refine ⟨a', ⟨b', hb⟩, ?_⟩
  have haR : algebraMap R I.ResidueField a' = algebraMap (R ⧸ I) I.ResidueField a := by
    rw [← Ideal.algebraMap_quotient_residueField_mk, ha']
  have hbR : algebraMap R I.ResidueField b' = algebraMap (R ⧸ I) I.ResidueField b.val := by
    rw [← Ideal.algebraMap_quotient_residueField_mk, hb']
  rw [hbR, haR]
  exact h

/-- A finite family of actual residue coefficients lifts in a common principal neighborhood. -/
theorem primeResidue_finite_family_lifts {ι : Type*} [Fintype ι] (c : ι → I.ResidueField) :
    ∃ r : I.primeCompl, ∀ i, ∃ z : Localization.Away r.val, principalToPrimeResidue I r z = c i := by
  classical
  choose a b hab using fun i => fraction_representation I (c i)
  let r : I.primeCompl := ∏ i, b i
  refine ⟨r, fun i => ?_⟩
  have hd : (b i).val ∣ r.val := by
    change (b i).val ∣ (∏ j, b j).val
    rw [Submonoid.coe_finsetProd]
    exact Finset.dvd_prod_of_mem (fun j => (b j).val) (Finset.mem_univ i)
  have hu : IsUnit (algebraMap R (Localization.Away r.val) (b i).val) :=
    IsLocalization.Away.isUnit_of_dvd r.val hd
  let z : Localization.Away r.val := algebraMap R (Localization.Away r.val) (a i) * ↑(hu.unit⁻¹)
  have hz : z * algebraMap R (Localization.Away r.val) (b i).val = algebraMap R (Localization.Away r.val) (a i) := by
    rw [← hu.unit_spec, mul_assoc]
    simp
  have hmap := congrArg (principalToPrimeResidue I r) hz
  rw [map_mul, principalToPrimeResidue_coeff, principalToPrimeResidue_coeff] at hmap
  have hne : algebraMap R I.ResidueField (b i).val ≠ 0 :=
    fun h => (b i).property (Ideal.algebraMap_residueField_eq_zero.mp h)
  exact ⟨z, mul_right_cancel₀ hne (hmap.trans (hab i).symm)⟩

/-- A polynomial over the actual prime residue field lifts on a principal neighborhood of that prime. -/
theorem primeResidue_polynomial_lifts (P : I.ResidueField[X]) :
    ∃ r : I.primeCompl, P ∈ Polynomial.lifts (principalToPrimeResidue I r) := by
  classical
  obtain ⟨r, h⟩ := primeResidue_finite_family_lifts I (fun i : P.support => P.coeff i.val)
  refine ⟨r, (Polynomial.lifts_iff_coeff_lifts P).mpr fun i => ?_⟩
  by_cases hi : i ∈ P.support
  · exact h ⟨i, hi⟩
  · refine ⟨0, ?_⟩
    rw [map_zero, Polynomial.notMem_support_iff.mp hi]

end WP.AlgebraicGeometry
