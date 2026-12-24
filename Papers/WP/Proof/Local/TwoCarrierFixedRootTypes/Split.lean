import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Matching
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Split
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.Critical WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.CutEdgeReindex
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair
open WP.V5.Stage1.FullPairAdmissible
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(D:MulticurveCutData n r)(roots:Fin 2→Fin D.components)
 (g B:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Exact branch split commutes with the fixed ORDERED physical types;
b=0 and its two independent genera are retained. -/
theorem fixed_types_full_kernel_code_split (typeGenus typeCusps:Fin 2→ℕ):
    (∑'p:FullSlotPattern (k1+k2),∑'N:FullMatching D (roots 0) (roots 1) p,
      if Matches D roots typeGenus typeCusps then
        fullAdmissiblePositiveKernel F D (roots 0) (roots 1) p N g B x R S hR hS j k hj hk f q else 0)=
    (∑'p:SlotPattern (k1+k2),∑'N:WP.V5.Stage1.JointMatching.NormalMatching D (roots 0) (roots 1) p,
      if Matches D roots typeGenus typeCusps then
        admissiblePositiveKernel F g B p (completeAllocationMatchingEquiv D (roots 0) (roots 1) p N).1
          (completeAllocationMatchingEquiv D (roots 0) (roots 1) p N).2.1 x R S hR hS j k hj hk f q else 0)+
    (∑'p:EmptyPatternIndex (k1+k2),∑'N:EmptyMatching D (roots 0) (roots 1) p.val p.property,
      if Matches D roots typeGenus typeCusps then
        emptyAdmissiblePositiveKernel F p.val p.property (D.genus (roots 0)) (D.genus (roots 1)) N.1 N.2.1
          g B x R S hR hS j k hj hk f q else 0):=by
  by_cases ht:Matches D roots typeGenus typeCusps
  · simpa only [ite_eq_left ht] using
      full_kernel_code_split F D (roots 0) (roots 1) g B x R S hR hS j k hj hk f q
  · simp only [ite_eq_right ht,tsum_zero,zero_add]

end WP.V5.Stage1.PairFixedTypes
