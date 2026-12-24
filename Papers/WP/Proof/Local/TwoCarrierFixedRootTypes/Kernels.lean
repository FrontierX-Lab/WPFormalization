import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.ExteriorPool
import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.EmptyPool
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Split
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyPooled
import Papers.WP.Proof.Local.TwoCarrierExactWP.KernelGuard

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.Critical WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.CutEdgeReindex
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair WP.V5.Stage1.FullPairAdmissible
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(g B:ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Fixed types commute with the original genuine exterior catalogue
indicator because the SAME nonzero kernel enforces admissibility. -/
theorem fixed_types_exterior_kernel
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (p:SlotPattern (k1+k2))(typeGenus typeCusps:Fin 2→ℕ):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'roots:Fin 2→Fin (T.cut o).components,
        ∑'N:WP.V5.Stage1.JointMatching.NormalMatching (T.cut o) (roots 0) (roots 1) p,
          if Matches (T.cut o) roots typeGenus typeCusps then
            admissiblePositiveKernel F g B p
              (completeAllocationMatchingEquiv (T.cut o) (roots 0) (roots 1) p N).1
              (completeAllocationMatchingEquiv (T.cut o) (roots 0) (roots 1) p N).2.1
              x R S hR hS j k hj hk f q else 0))=
    ∑'labels:(Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)),∑'e,
      if Matches ((WP.V5.Stage1.TwoRootSkeleton.twoRootSkeleton p e).cutData labels.1 labels.2)
        (WP.V5.Stage1.TwoRootSkeleton.selectedRoots p) typeGenus typeCusps then
        admissiblePositiveKernel F g B p labels e x R S hR hS j k hj hk f q else 0:=by
  have he:=fixed_types_exterior_pooled (g:=g) (n:=n) T p typeGenus typeCusps
    (fun labels e=>admissiblePositiveKernel F g B p labels e x R S hR hS j k hj hk f q)
  refine he.trans ?_
  apply tsum_congr
  intro labels
  apply tsum_congr
  intro e
  by_cases ht:Matches ((WP.V5.Stage1.TwoRootSkeleton.twoRootSkeleton p e).cutData labels.1 labels.2)
    (WP.V5.Stage1.TwoRootSkeleton.selectedRoots p) typeGenus typeCusps
  · simp only [ite_eq_left ht]
    exact WP.V5.Stage1.TwoCarrierExactWP.kernel_admissibility_guard F B p labels e x R S hR hS j k hj hk f q
  · simp only [ite_eq_right ht,ite_self]

/-- The exact b=0 type-filtered catalogue retains its two actual genera,
with NO fictitious exterior component or extra factor two. -/
theorem fixed_types_empty_kernel
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (p:FullSlotPattern (k1+k2))(hp:p.blocks=∅)(typeGenus typeCusps:Fin 2→ℕ):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'roots:Fin 2→Fin (T.cut o).components,
        ∑'N:EmptyMatching (T.cut o) (roots 0) (roots 1) p hp,
          if Matches (T.cut o) roots typeGenus typeCusps then
            emptyAdmissiblePositiveKernel F p hp ((T.cut o).genus (roots 0)) ((T.cut o).genus (roots 1))
              N.1 N.2.1 g B x R S hR hS j k hj hk f q else 0))=
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
      if Matches (@emptyNominalCut n r k1 k2 p hp e h0 h1 cs) (fun i:Fin 2=>i) typeGenus typeCusps then
        emptyAdmissiblePositiveKernel F p hp h0 h1 cs e g B x R S hR hS j k hj hk f q else 0:=by
  have he:=fixed_types_empty_pooled (g:=g) (n:=n) T p hp typeGenus typeCusps
    (fun h0 h1 cs e=>emptyAdmissiblePositiveKernel F p hp h0 h1 cs e g B x R S hR hS j k hj hk f q)
  refine he.trans ?_
  apply tsum_congr
  intro h0
  apply tsum_congr
  intro h1
  apply tsum_congr
  intro cs
  apply tsum_congr
  intro e
  by_cases ht:Matches (@emptyNominalCut n r k1 k2 p hp e h0 h1 cs) (fun i:Fin 2=>i) typeGenus typeCusps
  · simp only [ite_eq_left ht]
    exact empty_admissibility_guard F p hp h0 h1 cs e g B x R S hR hS j k hj hk f q
  · simp only [ite_eq_right ht,ite_self]

end WP.V5.Stage1.PairFixedTypes
