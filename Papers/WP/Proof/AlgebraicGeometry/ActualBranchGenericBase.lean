import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericDedekind

/-! Inverting all nonzero base constants realizes the genuine scheme generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A B] [Algebra A L]
    [Algebra R A] [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) L]

theorem generic_base :
    ∃ a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K),
      IsPullback (Spec.algebraMap A L) a (Spec.algebraMap R A) (Spec.algebraMap R K) := by
  let _ := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq' rfl
  have h (r : R⁰) : IsUnit (algebraMap R L r) :=
    IsLocalization.map_units L (⟨algebraMap R A r, r, r.property, rfl⟩ :
      Algebra.algebraMapSubmonoid A R⁰)
  let f : K →+* L := IsLocalization.lift h
  let _ := f.toAlgebra
  have : IsScalarTower R K L :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.lift_eq h r).symm
  have : Algebra.IsPushout R A K L := Algebra.isPushout_of_isLocalization R⁰ K A L
  exact ⟨Spec.algebraMap K L, isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R A K L)⟩

abbrev tensorRight (A B L : Type) [CommRing A] [CommRing B] [CommRing L]
    [Algebra A B] [Algebra A L] : Spec (CommRingCat.of (L ⊗[A] B)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom))

theorem tensor_square :
    IsPullback (tensorRight A B L) (Spec.algebraMap L (L ⊗[A] B))
      (Spec.algebraMap A B) (Spec.algebraMap A L) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A L B)).flip

theorem generic_affine [Algebra R B] [IsScalarTower R A B] :
    ∃ a : Spec (CommRingCat.of (L ⊗[A] B)) ⟶ Spec (CommRingCat.of K),
      IsPullback (tensorRight A B L) a (Spec.algebraMap R B) (Spec.algebraMap R K) := by
  obtain ⟨f, hf⟩ := generic_base (R := R) (K := K) (A := A) (L := L)
  have h : Spec.algebraMap A B ≫ Spec.algebraMap R A = Spec.algebraMap R B := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A B).symm)
  exact ⟨_, h ▸ (tensor_square (B := B)).paste_vert hf⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
