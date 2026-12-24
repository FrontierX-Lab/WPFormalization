import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Reorder
import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.EmptyPairPool
open WP.External WP.V5.Local WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- EXACT original cut catalogue on the missing b=0 branch. Two independent
genera, every original cusp label and physical edge order are summed before
the original full-index normalization. Unrealizable data contribute zero. -/
theorem actual_empty_pooled_catalogue_exact
    (w:ℕ→ℕ→(Fin n→Fin 2)→(Fin r≃Fin (Fintype.card (EmptyPair p)))→ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'M:EmptyMatching (T.cut o) (rho 0) (rho 1) p hEmpty,
          w ((T.cut o).genus (rho 0)) ((T.cut o).genus (rho 1)) M.1 M.2.1))=
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
        if CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs)
        then w h0 h1 cs e else 0 := by
  calc
    _=∑'o:T.Orbit g n r,∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),T.coefficient o*
          (∑'rho:Fin 2→Fin (T.cut o).components,
            ∑'_:RootedMatching (T.cut o) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs)
              rho (fun i:Fin 2=>i),w h0 h1 cs e):=by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _ho
      rw [all_roots_allocation_reorder (T.cut o) p hEmpty w,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro h0
      rw [←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro h1
      rw [←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro cs
      exact ENNReal.tsum_mul_left.symm
    _=∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),∑'o:T.Orbit g n r,T.coefficient o*
          (∑'rho:Fin 2→Fin (T.cut o).components,
            ∑'_:RootedMatching (T.cut o) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs)
              rho (fun i:Fin 2=>i),w h0 h1 cs e):=by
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
    _=_:=by
      apply tsum_congr
      intro h0
      apply tsum_congr
      intro h1
      apply tsum_congr
      intro cs
      apply tsum_congr
      intro e
      simpa only [tsum_fintype] using all_catalogue_admissible_weight T
        (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) (fun i:Fin 2=>i) (w h0 h1 cs e)

end WP.V5.Stage1.EmptyPairPool
