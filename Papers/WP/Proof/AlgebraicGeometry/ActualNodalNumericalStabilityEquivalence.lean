import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityOfFiniteAutomorphisms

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

/-- For the original connected curve in the stable range, numerical stability
on the genuine normalized components is equivalent to finite marked automorphisms. -/
theorem actualNodalMarkedFiniteAutomorphisms_iff_numerical [PreconnectedSpace X]
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g) :
    Finite (MarkedFamilyIso q q s s) ↔ ActualNodalMarkedNumericalStability q e s := by
  constructor
  · exact actualNodalMarkedNumericalStability_of_finiteMarkedAutomorphisms
      q e s hMark hNodal hDim hRange hGenus
  · intro h
    exact finite_actualNumericallyStableNodalMarkedAutomorphisms q e s hMark hNodal hDim h

end WP.AlgebraicGeometry.MarkedCurves
