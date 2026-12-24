import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionLineSource

/-! The affine source over a finite dominant coordinate projection, retaining both actions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R : Type} [CommRing R] {T N : Scheme.{0}}
    {p : T ⟶ Spec (CommRingCat.of R)} {x : T} [IsReduced N]
    [IsDomain R] [IsIntegrallyClosed R]
    {P : Type} [CommRing P] [Algebra R P] [IsDomain P] {F : R[X] →ₐ[R] P}

theorem node_source (D : Disc p x F) (j : N ⟶ T)
    [IsFinite j] (hj : GeneralizingMap j) (hf : F.toRingHom.Finite)
    (hi : Function.Injective F) :
    let _ := F.toRingHom.toAlgebra
    let A := Localization.Away D.s
    let H := Localization.Away (F D.s)
    ∃ (_ : Algebra A H) (B : Type) (_ : CommRing B) (_ : Algebra H B) (_ : Algebra A B)
      (_ : Algebra P B) (_ : Algebra R[X] B) (_ : Algebra R B)
      (w : Spec (CommRingCat.of B) ⟶ N), IsOpenImmersion w ∧
      IsPullback w (Spec.algebraMap H B) j D.inc ∧ w ≫ j ≫ p = Spec.algebraMap R B ∧
      IsScalarTower R R[X] B ∧ IsScalarTower R[X] A B ∧ IsScalarTower R A B ∧
      IsScalarTower R P B ∧ IsScalarTower R[X] P B ∧ IsScalarTower P H B ∧
      IsScalarTower R H B ∧ IsScalarTower A H B ∧ IsScalarTower R[X] A H ∧
      Module.Finite A B ∧ Algebra.HasGoingDown A B ∧ _root_.IsReduced B := by
  let _ := F.toRingHom.toAlgebra
  let A := Localization.Away D.s
  let H := Localization.Away (F D.s)
  have : Module.Finite R[X] P := hf
  have : IsScalarTower R R[X] P :=
    IsScalarTower.of_algebraMap_eq (fun a => (F.commutes a).symm)
  have hs : D.s ≠ 0 := fun e => D.unit.ne_zero (by rw [e, eval_zero])
  obtain ⟨a, h₀, hf₀, hg₀⟩ := localized_projection (P := R[X]) (A := P) hi D.s hs A H
  obtain ⟨B, hB, hH, w, hw, hp, hf₁, hg₁⟩ := affine_source j hj D.inc
  let _ := ((algebraMap H B).comp (algebraMap A H)).toAlgebra
  let _ := ((algebraMap H B).comp (algebraMap P H)).toAlgebra
  let _ := ((algebraMap H B).comp (algebraMap R[X] H)).toAlgebra
  let _ := ((algebraMap H B).comp (algebraMap R H)).toAlgebra
  have h₁ : IsScalarTower R[X] H B := IsScalarTower.of_algebraMap_eq' rfl
  have h₂ : IsScalarTower R H B := IsScalarTower.of_algebraMap_eq' rfl
  have h₃ : IsScalarTower P H B := IsScalarTower.of_algebraMap_eq' rfl
  have h₄ : IsScalarTower A H B := IsScalarTower.of_algebraMap_eq' rfl
  have h₅ : IsScalarTower R[X] A B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R[X] H B, IsScalarTower.algebraMap_apply R[X] A H,
      IsScalarTower.algebraMap_apply A H B]
  have h₆ : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq' rfl
  have h₇ : IsScalarTower R[X] P B := IsScalarTower.of_algebraMap_eq' rfl
  have h₈ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R P B, IsScalarTower.algebraMap_apply R R[X] P,
      IsScalarTower.algebraMap_apply R[X] P B]
  have h₉ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R R[X] B, IsScalarTower.algebraMap_apply R[X] A B,
      IsScalarTower.algebraMap_apply R R[X] A]
  refine ⟨a, B, hB, hH, inferInstance, inferInstance, inferInstance, inferInstance, w, hw, hp, ?_,
    h₈, h₅, h₉, h₆, h₇, h₃, h₂, h₄, h₀, Module.Finite.trans H B,
    Algebra.HasGoingDown.trans A H B, ?_⟩
  · rw [← Category.assoc, hp.w, Category.assoc, D.base]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  · exact (affine_isReduced_iff (CommRingCat.of B)).mp (isReduced_of_isOpenImmersion w)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
