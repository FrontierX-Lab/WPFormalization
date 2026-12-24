import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericLineEtale

/-! The generic chart of the local quadratic model is its tensor over the full line. -/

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

theorem affine_tower (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    Spec.algebraMap A B ≫ Spec.algebraMap R A = Spec.algebraMap R B := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A B).symm)

variable {G P A H L : Type} [CommRing G] [CommRing P] [CommRing A] [CommRing H]
    [CommRing L] [Algebra G P] [Algebra G A] [Algebra G H] [Algebra P H] [Algebra A H]
    [IsScalarTower G P H] [IsScalarTower G A H] [Algebra G L] [Algebra A L]
    [IsScalarTower G A L]

theorem node_tensor_window (s : G) [IsLocalization.Away s A]
    [IsLocalization.Away (algebraMap G P s) H] :
    ∃ t : Spec (CommRingCat.of (L ⊗[G] P)) ⟶ Spec (CommRingCat.of H),
      IsPullback t (Spec.algebraMap L (L ⊗[G] P)) (Spec.algebraMap A H) (Spec.algebraMap A L) ∧
      t ≫ Spec.algebraMap P H = tensorRight G P L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid P (Submonoid.powers s)) H := by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact inferInstanceAs (IsLocalization.Away (algebraMap G P s) H)
  have : Algebra.IsPushout G P A H :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers s) A P H
  have h : IsPullback (Spec.algebraMap P H) (Spec.algebraMap A H)
      (Spec.algebraMap G P) (Spec.algebraMap G A) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout G P A H)
  have h' := tensor_square (A := G) (B := P) (L := L)
  rw [← affine_tower G A L] at h'
  let t := h.lift (tensorRight G P L)
    (Spec.algebraMap L (L ⊗[G] P) ≫ Spec.algebraMap A L)
    (h'.w.trans (Category.assoc _ _ _).symm)
  have ht : t ≫ Spec.algebraMap P H = tensorRight G P L := h.lift_fst _ _ _
  refine ⟨t, IsPullback.of_right ?_ (h.lift_snd _ _ _) h, ht⟩
  rwa [ht]

variable {B : Type} [CommRing B] [Algebra A B] [Algebra H B] [Algebra P B]
    [IsScalarTower A H B] [IsScalarTower P H B]

omit [Algebra G A] [Algebra G H] [IsScalarTower G P H]
  [IsScalarTower G A H] [IsScalarTower G A L] in
theorem node_tensor_source {t : Spec (CommRingCat.of (L ⊗[G] P)) ⟶ Spec (CommRingCat.of H)}
    (ht : IsPullback t (Spec.algebraMap L (L ⊗[G] P)) (Spec.algebraMap A H)
      (Spec.algebraMap A L)) (ht' : t ≫ Spec.algebraMap P H = tensorRight G P L) :
    ∃ z : Spec (CommRingCat.of (L ⊗[A] B)) ⟶ Spec (CommRingCat.of (L ⊗[G] P)),
      IsPullback (tensorRight A B L) z (Spec.algebraMap H B) t ∧
      z ≫ Spec.algebraMap L (L ⊗[G] P) = Spec.algebraMap L (L ⊗[A] B) ∧
      z ≫ tensorRight G P L = tensorRight A B L ≫ Spec.algebraMap P B := by
  have h := tensor_square (A := A) (B := B) (L := L)
  rw [← affine_tower A H B] at h
  let z := ht.lift (tensorRight A B L ≫ Spec.algebraMap H B)
    (Spec.algebraMap L (L ⊗[A] B)) ((Category.assoc _ _ _).trans h.w)
  have hz : z ≫ Spec.algebraMap L (L ⊗[G] P) = Spec.algebraMap L (L ⊗[A] B) :=
    ht.lift_snd _ _ _
  have h' : IsPullback (tensorRight A B L) z (Spec.algebraMap H B) t := by
    refine IsPullback.of_bot ?_ (ht.lift_fst _ _ _).symm ht
    rwa [hz]
  refine ⟨z, h', hz, ?_⟩
  rw [← ht', ← Category.assoc, ← h'.w, Category.assoc, affine_tower]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
