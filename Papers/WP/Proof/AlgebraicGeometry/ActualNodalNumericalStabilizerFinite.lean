import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusAutomorphismFinite

/-! The original nodal curve has finite automorphisms from numerical component stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n m : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))

private abbrev v (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev P (j : Fin (n + 1)) := originalNormalizedSpecialPoints q e s j
private abbrev g (j : Fin (n + 1)) :=
  Module.finrank K (nativeStructureCohomology (v e j ≫ q) 1)

/-- Numerical positivity of the genuine logarithmic degree on every
normalized component implies finiteness of the original nodal marked automorphism group. -/
theorem finite_actualNumericallyStableNodalMarkedAutomorphisms
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hNumeric : ∀ j, 2 < 2 * g q e j + Nat.card (P q e s j)) :
    Finite (MarkedFamilyIso q q s s) := by
  refine finite_actualNumericallyStableNodalMarkedAutomorphisms_of_positiveGenus
    q e s hMark hNodal hDim hNumeric ?_
  intro j k p hPos
  exact finite_actualNormalizedPositiveGenus_markedAutomorphisms q e s j hMark hNodal hDim hPos p

end WP.AlgebraicGeometry.MarkedCurves
