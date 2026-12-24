import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNormalizedComponentSpecialPointBound
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

/-! Positivity on retained normalized components implies stability of the unmarked nodal image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev noMarks {K : Type} [Field K] (X : Scheme.{0}) :
    Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0

private abbrev normalized {X : Scheme.{0}} (Z : IrreducibleComponent X) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent Z)

private abbrev ground {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of K)) (Z : IrreducibleComponent X) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent Z) ≫
    actualReducedCurveComponentι Z ≫ p

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] [IsNoetherian Y] [IsReduced Y]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (q : Y ⟶ Spec (CommRingCat.of K)) [IsProper q] {m n : ℕ}
    (e : Fin (m + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)

/-- Each output component has an actual over-field normalization isomorphism from an
original component of positive unmarked degree, and retains at least its original branches. -/
def ActualUnmarkedNormalizedStabilityComparison : Prop :=
  ∀ j, ∃ i,
    (2 < 2 * Module.finrank K (nativeStructureCohomology (ground p (e i)) 1) +
      Nat.card (originalNormalizedSpecialPoints p e (noMarks X) i)) ∧
    ∃ E : normalized (e i) ≅ normalized (e' j),
      E.hom ≫ ground q (e' j) = ground p (e i) ∧
      Nat.card (originalNormalizedSpecialPoints p e (noMarks X) i) ≤
        Nat.card (originalNormalizedSpecialPoints q e' (noMarks Y) j)

/-- The actual comparisons carry the numerical inequality to each unmarked
output component, including a component on which the new node is a self-node. -/
theorem actualUnmarkedNumericalStability_of_normalizedComparison
    (H : ActualUnmarkedNormalizedStabilityComparison p q e e') : ∀ j,
    2 < 2 * Module.finrank K (nativeStructureCohomology (ground q (e' j)) 1) +
      Nat.card (originalNormalizedSpecialPoints q e' (noMarks Y) j) := by
  intro j
  obtain ⟨i, hi, E, hE, hBranches⟩ := H j
  have hRank : Module.finrank K (nativeStructureCohomology (ground p (e i)) 1) =
      Module.finrank K (nativeStructureCohomology (ground q (e' j)) 1) :=
    (nativeStructureCohomologyIso (ground p (e i)) (ground q (e' j)) E hE 1).finrank_eq.symm
  rw [hRank] at hi
  exact hi.trans_le (Nat.add_le_add_left hBranches _)

end WP.AlgebraicGeometry.MarkedCurves
