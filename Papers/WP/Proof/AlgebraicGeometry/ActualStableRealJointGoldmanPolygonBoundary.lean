import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygonMate

/-! The product of all routed boundary loops is trivial after abelianization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup Set
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open _root_.Topology UniformMatching

variable {p b : ℕ} {v : Quot (OrientableRel p b)}
local notation "X₀" => Quot (OrientableRel p b)
local notation "C₀" => Corner p b
local notation "D₀" => Complex.ClosedUnitDisc

theorem routed_boundary_product (h : 1 ≤ p ∨ 1 ≤ b)
    (q : ∀ j : Fin b, Path v (freeArc p b j 0)) :
    ∏ j : Fin b, Abelianization.of (routedLoopClass (q j) (canonicalBoundaryLoop p b h j)) = 1 := by
  let _ := disc_contractible
  let _ : PathConnectedSpace (Quot (OrientableRel p b)) :=
    (Quot.mk_surjective (r := OrientableRel p b)).pathConnectedSpace continuous_quot_mk
  let r (x : X₀) := PathConnectedSpace.somePath v x
  refine Eq.trans ?_ (free_edge_product r)
  apply Finset.prod_congr rfl
  intro j _
  rw [← edge_routed r]
  exact edge_change r _ _ (fun _ => rfl)

end WP.Topology.CanonicalOrientableBoundary
