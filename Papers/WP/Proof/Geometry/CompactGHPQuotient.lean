import Papers.WP.Proof.Geometry.Classical.FiniteRootedGHP
import Papers.WP.Proof.Geometry.RepresentativeInfimum

/-! Own whole-carrier GHP quotient proofs; the original Quot and sInf are displayed.
This module does not import V5MeasuredTopologies or any admitted GP/GHP bundle. -/
noncomputable section
namespace WP.V5.MeasuredGeometry
namespace CompactGHPQuotient

open Set

theorem measured_isometry_refl (X : CompactPointedMeasured) :
    RootedMeasuredIsometry X.toPointedMeasured X.toPointedMeasured := by
  refine ⟨IsometryEquiv.refl _, rfl, ?_⟩
  change MeasureTheory.Measure.map id _ = _
  exact MeasureTheory.Measure.map_id

theorem relation_equivalence : Equivalence (fun X Y : CompactPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  apply RepresentativeInfimum.relation_equivalence _
    (fun X Y : CompactPointedMeasured => compactGHP X.toPointedMeasured Y.toPointedMeasured)
  · exact measured_isometry_refl
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).1
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).2.1
  · intro X Y Z
    exact (Classical.compact_finite_rooted_ghp X Y Z).2.2.1
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).2.2.2

theorem quotient_eq_iff (X Y : CompactPointedMeasured) :
    Quot.mk (fun A B : CompactPointedMeasured =>
        RootedMeasuredIsometry A.toPointedMeasured B.toPointedMeasured) X =
      Quot.mk (fun A B : CompactPointedMeasured =>
        RootedMeasuredIsometry A.toPointedMeasured B.toPointedMeasured) Y ↔
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured :=
  RepresentativeInfimum.quotient_eq_iff _ relation_equivalence X Y

theorem representative_inf_eq (X Y : CompactPointedMeasured) :
    sInf {δ : ℝ | ∃ A B : CompactPointedMeasured,
      Quot.mk (fun C D : CompactPointedMeasured =>
        RootedMeasuredIsometry C.toPointedMeasured D.toPointedMeasured) A =
        Quot.mk (fun C D : CompactPointedMeasured =>
          RootedMeasuredIsometry C.toPointedMeasured D.toPointedMeasured) X ∧
      Quot.mk (fun C D : CompactPointedMeasured =>
        RootedMeasuredIsometry C.toPointedMeasured D.toPointedMeasured) B =
        Quot.mk (fun C D : CompactPointedMeasured =>
          RootedMeasuredIsometry C.toPointedMeasured D.toPointedMeasured) Y ∧
      δ = compactGHP A.toPointedMeasured B.toPointedMeasured} =
      compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  apply RepresentativeInfimum.representative_inf_eq _ _ relation_equivalence
  apply RepresentativeInfimum.distance_invariant
  · intro A B
    exact (Classical.compact_finite_rooted_ghp A B A).2.1
  · intro A B C
    exact (Classical.compact_finite_rooted_ghp A B C).2.2.1
  · intro A B
    exact (Classical.compact_finite_rooted_ghp A B A).2.2.2

theorem metric_axioms :
    let D := fun x y : Quot (fun X Y : CompactPointedMeasured =>
        RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) =>
      sInf {δ : ℝ | ∃ X Y : CompactPointedMeasured,
        Quot.mk (fun A B : CompactPointedMeasured =>
          RootedMeasuredIsometry A.toPointedMeasured B.toPointedMeasured) X = x ∧
        Quot.mk (fun A B : CompactPointedMeasured =>
          RootedMeasuredIsometry A.toPointedMeasured B.toPointedMeasured) Y = y ∧
        δ = compactGHP X.toPointedMeasured Y.toPointedMeasured}
    (∀ x y, 0 ≤ D x y) ∧
    (∀ x y, D x y = D y x) ∧
    (∀ x y z, D x z ≤ D x y + D y z) ∧
    (∀ x y, D x y = 0 ↔ x = y) := by
  apply RepresentativeInfimum.metric_laws _ _ measured_isometry_refl
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).1
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).2.1
  · intro X Y Z
    exact (Classical.compact_finite_rooted_ghp X Y Z).2.2.1
  · intro X Y
    exact (Classical.compact_finite_rooted_ghp X Y X).2.2.2

end CompactGHPQuotient
end WP.V5.MeasuredGeometry
