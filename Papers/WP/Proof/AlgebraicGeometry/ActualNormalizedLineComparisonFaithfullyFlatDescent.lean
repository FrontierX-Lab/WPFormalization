import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Away.Basic

/-! An exact unit comparison between two actual affine line frames
descends from a faithfully flat algebra when their differential maps
agree up to that unit and one original coefficient is regular. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A C : Type) [CommRing A] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C]

private abbrev Pair := C ⊗[A] C
private abbrev left : C →ₐ[A] Pair A C := Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev right : C →ₐ[A] Pair A C := Algebra.TensorProduct.includeRight (R := A)

private theorem exists_of_equal_overlap_coefficients (z : C)
    (h : left A C z = right A C z) :
    ∃ a : A, algebraMap A C a = z := by
  let T := Pair A C
  let y : (CommRingCat.equalizerFork
    (CommRingCat.pushoutCocone A C C).inl (CommRingCat.pushoutCocone A C C).inr).pt := ⟨z, h⟩
  obtain ⟨a, ha⟩ :=
    (Algebra.codRestrictEqLocusPushoutCocone.bijective_of_faithfullyFlat A C).surjective y
  exact ⟨a, congrArg (fun w ↦ w.val) ha⟩

set_option maxHeartbeats 1300000 in
-- The actual equalizer carries both the section unit and its literal inverse.
/-- Unit coefficients with equal images on the genuine faithfully
flat tensor overlap are the unique pullback of an original unit. -/
theorem actualUnit_descends_of_tensorOverlapEquality (c : Cˣ)
    (hUnit : left A C (c : C) = right A C (c : C)) :
    ∃! a : Aˣ, algebraMap A C (a : A) = c := by
  let T := Pair A C
  let l := left A C
  let r := right A C
  have hUnit' : Units.map l.toMonoidHom c = Units.map r.toMonoidHom c := Units.ext hUnit
  have hInv : l ((c⁻¹ : Cˣ) : C) = r ((c⁻¹ : Cˣ) : C) :=
    congrArg (fun u : Tˣ ↦ ((u⁻¹ : Tˣ) : T)) hUnit'
  obtain ⟨a, ha⟩ := exists_of_equal_overlap_coefficients A C (c : C) hUnit
  obtain ⟨b, hb⟩ := exists_of_equal_overlap_coefficients A C ((c⁻¹ : Cˣ) : C) hInv
  have hab : a * b = 1 := by
    apply (FaithfulSMul.algebraMap_injective A C)
    rw [map_mul, ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  let v : Aˣ := ⟨a, b, hab, mul_comm _ _ |>.trans hab⟩
  refine ⟨v, ha, fun u hu ↦ ?_⟩
  apply Units.ext
  exact FaithfulSMul.algebraMap_injective A C (hu.trans ha.symm)

set_option maxHeartbeats 1400000 in
-- Localization stays injective on a genuine flat tensor overlap along a regular ground element.
/-- A unit on an actual faithfully flat affine chart descends
uniquely if its two images agree on the actual principal open of
a regular ground coefficient on the same tensor overlap. -/
theorem actualUnit_descends_of_denseTensorOverlapEquality
    (a : A) (ha : IsRegular a) (c : Cˣ)
    (D : Type) [CommRing D] [Algebra (Pair A C) D]
    [IsLocalization.Away (algebraMap A (Pair A C) a) D]
    (hD : algebraMap (Pair A C) D (left A C (c : C)) =
      algebraMap (Pair A C) D (right A C (c : C))) :
    ∃! b : Aˣ, algebraMap A C (b : A) = c := by
  let T := Pair A C
  have hReg : IsSMulRegular T a := Module.Flat.isSMulRegular_of_isRegular ha
  have hLeft : IsLeftRegular (algebraMap A T a) := by
    intro z w h
    apply hReg
    simpa only [Algebra.smul_def] using h
  have hMem : algebraMap A T a ∈ T⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp ⟨hLeft, hLeft.right_of_commute (fun _ ↦ Commute.all _ _)⟩
  have hPowers : Submonoid.powers (algebraMap A T a) ≤ T⁰ :=
    Submonoid.powers_le.mpr hMem
  exact actualUnit_descends_of_tensorOverlapEquality A C c ((IsLocalization.injective D hPowers) hD)

set_option maxHeartbeats 1550000 in
-- Clear the regular original value to identify both actual faithfully flat overlap units.
/-- A genuine unit relating two families of original coefficients
descends if one corresponding original coefficient is regular. -/
theorem actualAffineLineUnitComparison_of_regularValue_descends
    {J : Type} (p q : J → A) (j : J)
    (hReg : IsRegular (p j)) (c : Cˣ)
    (h : ∀ x, algebraMap A C (q x) = (c : C) * algebraMap A C (p x)) :
    ∃! a : Aˣ, algebraMap A C (a : A) = c ∧ ∀ x, q x = (a : A) * p x := by
  let T := Pair A C
  let l := left A C
  let r := right A C
  have hl : algebraMap A T (q j) = l (c : C) * algebraMap A T (p j) := by
    rw [← l.commutes (q j), h j, map_mul, l.commutes]
  have hr : algebraMap A T (q j) = r (c : C) * algebraMap A T (p j) := by
    rw [← r.commutes (q j), h j, map_mul, r.commutes]
  have hUnit : l (c : C) = r (c : C) := by
    have hSMul : IsSMulRegular T (p j) := Module.Flat.isSMulRegular_of_isRegular hReg
    apply hSMul
    simp only [Algebra.smul_def]
    rw [mul_comm _ (l (c : C)), mul_comm _ (r (c : C)), ← hl, ← hr]
  obtain ⟨v, hv, hu⟩ := actualUnit_descends_of_tensorOverlapEquality A C c hUnit
  refine ⟨v, ⟨hv, ?_⟩, fun u h' ↦ hu u h'.1⟩
  intro x
  apply (FaithfulSMul.algebraMap_injective A C)
  rw [map_mul, hv]
  exact h x

set_option maxHeartbeats 1650000 in
-- Clear the common regular coefficient on the original tensor overlap and descend the unit and inverse.
/-- A unit comparison of the same affine line maps over a faithfully
flat algebra descends uniquely when one original input has regular
coefficient. The descended unit preserves every original input. -/
theorem actualAffineLineUnitComparison_of_regularCoefficient_descends
    {M : Type} [AddCommGroup M] [Module A M] (p q : M →ₗ[A] A) (m : M)
    (hReg : IsRegular (p m)) (c : Cˣ)
    (h : ∀ x, algebraMap A C (q x) = (c : C) * algebraMap A C (p x)) :
    ∃! a : Aˣ, algebraMap A C (a : A) = c ∧ ∀ x, q x = (a : A) * p x :=
  actualAffineLineUnitComparison_of_regularValue_descends A C p q m hReg c h

end WP.AlgebraicGeometry.MarkedCurves
