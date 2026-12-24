import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Allocations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.EmptyPairPool
open WP.External WP.V5.Local WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.RootedMatchingIndex
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- Exact independent genus/cusp/edge order before BOTH ordered actual
root preimages and whole matching fibres. No multiplicity is estimated. -/
theorem all_roots_allocation_reorder
    (w:ℕ→ℕ→(Fin n→Fin 2)→(Fin r≃Fin (Fintype.card (EmptyPair p)))→ℝ≥0∞):
    (∑'rho:Fin 2→Fin D.components,
      ∑'M:EmptyMatching D (rho 0) (rho 1) p hEmpty,
        w (D.genus (rho 0)) (D.genus (rho 1)) M.1 M.2.1)=
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
        ∑'rho:Fin 2→Fin D.components,
          ∑'_:RootedMatching D (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) rho (fun i:Fin 2=>i),
            w h0 h1 cs e := by
  calc
    _=∑'rho:Fin 2→Fin D.components,
        ∑'a:AllocationMatches D rho p hEmpty,w a.1 a.2.1 a.2.2.1 a.2.2.2.1:=by
      apply tsum_congr
      intro rho
      exact allocation_weighted_NN D rho p hEmpty
        (fun a=>w a.1 a.2.1 a.2.2.1 a.2.2.2.1)
    _=∑'rho:Fin 2→Fin D.components,∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
          ∑'_:RootedMatching D (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) rho (fun i:Fin 2=>i),
            w h0 h1 cs e:=by simp only [AllocationMatches,ENNReal.tsum_sigma']
    _=_:=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro h0
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro h1
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro cs
      exact ENNReal.tsum_comm

end WP.V5.Stage1.EmptyPairPool
