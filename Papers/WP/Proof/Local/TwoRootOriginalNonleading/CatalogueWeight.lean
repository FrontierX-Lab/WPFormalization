import Papers.WP.Proof.Local.TwoRootOriginalNonleading.CompleteCatalogue

/-! Exact pooling of every physical cut and every ordered root in the
original nonleading allocation kernel. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u v w z

namespace WP.V5.Stage1.JointPositiveKernel

open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.OrderedPairCut WP.V5.Stage1.RootedMatchingIndex
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.PairCatalogue

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) (F : FibreFamily G)
  (g M : ℕ) {n r k₁ k₂ : ℕ} (p : SlotPattern (k₁ + k₂))
  (x : PositiveLengths r) (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
  (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (f : BorelWindowTest R j) (q : BorelWindowTest S k)

local notation "K" => fun a e =>
  nonleadingAllocationKernel F g M (n := n) p a e x R S hR hS j k hj hk f q

set_option maxHeartbeats 3600000 in
-- The proof reindexes the actual cut, roots and matching while preserving their orientation weights.
open scoped Classical in
/-- Original weighted catalogue pooling is an equality for the literal
nonleading kernel, including zero or unrealizable codes and all orders.
The full actual orientation index cancels for every surviving term. -/
theorem actual_nonleading_pooled_catalogue_eq (hLarge : 2 * (M + 2) < g) :
    (∑ o : T.Orbit g n r, T.coefficient o*
      (∑' rho : Fin 2 → Fin (T.cut o).components,
        ∑' N : NormalMatching (T.cut o) (rho 0) (rho 1) p,
          K (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1)) =
      ∑' a, ∑' e, K a e := by
  calc
    _ = ∑' o : T.Orbit g n r, ∑' a, ∑' e, T.coefficient o*
        (∑' rho : Fin 2 → Fin (T.cut o).components,
          ∑' _I : RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p), K a e) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _
      rw [pooled_code_matching_tsum (T.cut o) p K,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro a
      exact ENNReal.tsum_mul_left.symm
    _ = ∑' a, ∑' e, ∑' o : T.Orbit g n r, T.coefficient o*
        (∑' rho : Fin 2 → Fin (T.cut o).components,
          ∑' _I : RootedMatching (T.cut o) ((twoRootSkeleton p e).cutData a.1 a.2)
            rho (selectedRoots p), K a e) := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_comm]
    _ = _ := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro e
      by_cases hz : K a e = 0
      · simp only [hz,tsum_zero,mul_zero]
      · obtain ⟨hst,hConn,hEuler,_⟩ :=
          nonleading_allocation_support F g M p a e x R S hR hS j k hj hk f q hz
        have hAd : admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q ≠ 0 := by
          intro h
          apply hz
          simp [nonleadingAllocationKernel,h]
        have h3 := admissible_kernel_nonzero_components_ge_three p e F g M hLarge a x
          R S hR hS j k hj hk f q hAd
        simpa only [tsum_fintype] using
          actual_catalogue_ordered_root_weight T ((twoRootSkeleton p e).cutData a.1 a.2)
            hst hConn h3 hEuler (selectedRoots p) (K a e)

end WP.V5.Stage1.JointPositiveKernel
