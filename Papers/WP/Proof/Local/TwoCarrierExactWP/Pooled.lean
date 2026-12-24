import Papers.WP.Proof.Local.TwoCarrierExactWP.Catalogue
import Papers.WP.Proof.Local.TwoRootPooledCodes.Roots

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.PooledPair
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r k1 k2:ℕ}(p:SlotPattern (k1+k2))

/-- EXACT whole-catalogue enumeration for a fixed combined slot pattern.
Every genus/cusp map and physical edge order is retained. The realizability
indicator is the actual ordinary stable/connected/Euler condition. -/
theorem actual_pooled_catalogue_exact
    (h3:3≤Fintype.card (Vertex p)+1)
    (weight:((Fin (Fintype.card (Vertex p)+1)→ℕ)×
      (Fin n→Fin (Fintype.card (Vertex p)+1)))→
      (Fin r≃Fin (Fintype.card p.Edge))→ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'M:NormalMatching (T.cut o) (rho 0) (rho 1) p,
          weight (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).1
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).2.1))=
    ∑'a,∑'e,if CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2)
      then weight a e else 0 := by
  calc
    _=(∑'o:T.Orbit g n r,∑'a,∑'e,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
          rho (selectedRoots p),weight a e)):=by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _ho
      rw [pooled_code_matching_tsum (T.cut o) p weight,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro a
      exact (ENNReal.tsum_mul_left).symm
    _=(∑'a,∑'e,∑'o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
          rho (selectedRoots p),weight a e)):=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_comm]
    _=_:=by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro e
      simpa only [tsum_fintype] using actual_catalogue_admissible_weight T
        ((twoRootSkeleton p e).cutData a.1 a.2) h3 (selectedRoots p) (weight a e)

end WP.V5.Stage1.TwoCarrierExactWP
