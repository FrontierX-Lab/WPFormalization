import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionLocalizedBase

/-! An affine source above the centred line with all base actions. -/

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

theorem line_source (D : Disc p x (lineCoordinate R)) (j : N ⟶ T)
    [IsFinite j] (hj : GeneralizingMap j) :
    let A := Localization.Away D.s
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra R[X] B) (_ : Algebra R B)
      (w : Spec (CommRingCat.of B) ⟶ N), IsOpenImmersion w ∧
      IsPullback w (Spec.algebraMap A B) j D.inc ∧ w ≫ j ≫ p = Spec.algebraMap R B ∧
      IsScalarTower R R[X] B ∧ IsScalarTower R[X] A B ∧ IsScalarTower R A B ∧
      Module.Finite A B ∧ Algebra.HasGoingDown A B ∧ _root_.IsReduced B := by
  let A := Localization.Away D.s
  obtain ⟨B, hB, hA, w, hw, hp, hf, hg⟩ := affine_source (A := A) j hj D.inc
  let _ := ((algebraMap A B).comp (algebraMap R[X] A)).toAlgebra
  let _ := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have h₁ : IsScalarTower R[X] A B := IsScalarTower.of_algebraMap_eq' rfl
  have h₂ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have h₃ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R R[X] A,
      IsScalarTower.algebraMap_apply R[X] A B]
  refine ⟨B, hB, hA, inferInstance, inferInstance, w, hw, hp, ?_, h₃, h₁, h₂, hf, hg, ?_⟩
  · rw [← Category.assoc, hp.w, Category.assoc, D.base]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  · exact (affine_isReduced_iff (CommRingCat.of B)).mp (isReduced_of_isOpenImmersion w)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
