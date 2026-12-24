import Papers.WP.Proof.Local.TwoRootPooledCodes.Roots

/-! The one-sided original catalogue estimate with coefficient ONE. The
joint weight may include the actual finite root-type cutoff and the two
source integrals; all remaining allocations remain in the same kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.PooledPair
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.PairCatalogue
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))

/-- Pool ALL actual roots inside the SAME actual catalogue sum. The exact
matching-index law and once-only cut classification give coefficient one,
not an unspecified constant. No target realization is required for ≤. -/
theorem actual_pooled_code_catalogue_le (h3 : 3≤Fintype.card (Vertex p)+1)
    (weight : ((Fin (Fintype.card (Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (Vertex p)+1)))→
      (Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))→ℝ≥0∞) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑'rho : Fin 2→Fin (T.cut o).components,
        ∑'M : NormalMatching (T.cut o) (rho 0) (rho 1) p,
          weight (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).1
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).2.1))≤
      ∑'a,∑'e,weight a e:=by
  calc
    _=(∑'o : T.Orbit g n r,∑'a,∑'e,T.coefficient o*
        (∑'rho : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p),weight a e)):=by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _ho
      rw [pooled_code_matching_tsum (T.cut o) p weight,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro a
      exact (ENNReal.tsum_mul_left).symm
    _=(∑'a,∑'e,∑'o : T.Orbit g n r,T.coefficient o*
        (∑'rho : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p),weight a e)):=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_comm]
    _≤_:=by
      apply ENNReal.tsum_le_tsum
      intro a
      apply ENNReal.tsum_le_tsum
      intro e
      simpa only [tsum_fintype] using
        actual_catalogue_ordered_root_weight_le T ((twoRootSkeleton p e).cutData a.1 a.2)
          h3 (selectedRoots p) (weight a e)

end WP.V5.Stage1.PooledPair
