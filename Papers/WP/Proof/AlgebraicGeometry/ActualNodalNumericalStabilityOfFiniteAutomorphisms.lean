import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedStableLogarithmicDegreeBound

/-! Numerical stability and geometric stability on the same original nodal marked curve. -/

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

private abbrev base (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j) ≫ q

/-- The genuine logarithmic numerical stability condition on the original
normalized components, using their original conductor branches and marking. -/
def ActualNodalMarkedNumericalStability : Prop :=
  ∀ j, 2 < 2 * Module.finrank K (nativeStructureCohomology (base q e j) 1) +
    Nat.card (originalNormalizedSpecialPoints q e s j)

/-- Finite marked automorphisms imply the numerical lower bound on the actual
normalized components of the original connected curve. -/
theorem actualNodalMarkedNumericalStability_of_finiteMarkedAutomorphisms [PreconnectedSpace X]
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g)
    (hFinite : Finite (MarkedFamilyIso q q s s)) :
    ActualNodalMarkedNumericalStability q e s := by
  intro j
  let : Finite (MarkedFamilyIso q q s s) := hFinite
  have h := actualNormalizedStableLogarithmicDegreeBound
    q e s j hNodal hDim hMark hRange hGenus
  let p := actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hMark hNodal hDim
  change 2 < 2 * Module.finrank K (nativeStructureCohomology (base q e j) 1) +
    Nat.card (originalNormalizedSpecialPoints q e s j)
  rw [← Nat.card_congr p]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
