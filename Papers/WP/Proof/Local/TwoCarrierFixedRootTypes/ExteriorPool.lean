import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Matching
import Papers.WP.Proof.Local.TwoCarrierExactWP.Pooled
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r k1 k2:ℕ}(p:SlotPattern (k1+k2))

/-- Exact original catalogue pooling WITH a fixed ordered root-type
filter. The weight is arbitrary, so this is not a cardinal estimate
substituted for a weighted formula. -/
theorem fixed_types_exterior_pooled (h a:Fin 2→ℕ)
    (weight:((Fin (Fintype.card (Vertex p)+1)→ℕ)×
      (Fin n→Fin (Fintype.card (Vertex p)+1)))→
      (Fin r≃Fin (Fintype.card p.Edge))→ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'M:NormalMatching (T.cut o) (rho 0) (rho 1) p,
          if Matches (T.cut o) rho h a then
            weight (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).1
              (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p M).2.1
          else 0))=
    ∑'labels,∑'e,
      if CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData labels.1 labels.2) then
        if Matches ((twoRootSkeleton p e).cutData labels.1 labels.2) (selectedRoots p) h a then
          weight labels e else 0
      else 0:=by
  have he:=actual_pooled_catalogue_exact (g:=g) (n:=n) T p (slot_vertices_ge_three p)
    (fun labels e=>if Matches ((twoRootSkeleton p e).cutData labels.1 labels.2) (selectedRoots p) h a
      then weight labels e else 0)
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro o _ho
  apply congrArg (fun z:ℝ≥0∞=>T.coefficient o*z)
  apply tsum_congr
  intro roots
  apply tsum_congr
  intro M
  rw [←normal_matching_types (T.cut o) roots p M h a]

end WP.V5.Stage1.PairFixedTypes
