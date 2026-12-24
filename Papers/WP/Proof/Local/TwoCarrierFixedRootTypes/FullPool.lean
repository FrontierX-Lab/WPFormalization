import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Split
import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Kernels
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
open WP.V5.Stage1.TwoRootSkeleton
private theorem finite_weighted_tsum {O A:Type*}[Fintype O](c:O→ℝ≥0∞)(v:O→A→ℝ≥0∞):
    (∑o,c o*(∑'a,v o a))=∑'a,∑o,c o*v o a:=by
  rw [←tsum_fintype (L:=.unconditional _)]
  conv_lhs=>arg 1;intro o;rw [←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [tsum_fintype]

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(g B:ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Original exact catalogue, now with fixed ordered genus/cusp types
in BOTH branches before normalization. No root type is counted twice. -/
theorem fixed_types_full_pooled
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (typeGenus typeCusps:Fin 2→ℕ):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'p:FullSlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:FullMatching (T.cut o) (rho 0) (rho 1) p,
          if Matches (T.cut o) rho typeGenus typeCusps then
            fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q else 0))=
    (∑'p:SlotPattern (k1+k2),
      ∑'labels:(Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),
        if Matches ((twoRootSkeleton p e).cutData labels.1 labels.2) (selectedRoots p) typeGenus typeCusps then
          admissiblePositiveKernel F g B p labels e x R S hR hS j k hj hk f q else 0)+
    (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
        if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs)
          (fun i:Fin 2=>i) typeGenus typeCusps then
          emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g B x R S hR hS j k hj hk f q else 0):=by
  have hsplit(o:T.Orbit g n r):
      (∑'p:FullSlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:FullMatching (T.cut o) (rho 0) (rho 1) p,
          if Matches (T.cut o) rho typeGenus typeCusps then
            fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q else 0)=
      (∑'p:SlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:WP.V5.Stage1.JointMatching.NormalMatching (T.cut o) (rho 0) (rho 1) p,
          if Matches (T.cut o) rho typeGenus typeCusps then
            admissiblePositiveKernel F g B p (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
              (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1 x R S hR hS j k hj hk f q else 0)+
      (∑'p:EmptyPatternIndex (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:EmptyMatching (T.cut o) (rho 0) (rho 1) p.val p.property,
          if Matches (T.cut o) rho typeGenus typeCusps then
            emptyAdmissiblePositiveKernel F p.val p.property ((T.cut o).genus (rho 0)) ((T.cut o).genus (rho 1))
              N.1 N.2.1 g B x R S hR hS j k hj hk f q else 0):=by
    rw [ENNReal.tsum_comm]
    simp_rw [fixed_types_full_kernel_code_split F]
    rw [ENNReal.tsum_add]
    exact congrArg₂ (fun a b:ℝ≥0∞=>a+b) ENNReal.tsum_comm ENNReal.tsum_comm
  simp_rw [hsplit,mul_add]
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (fun a b:ℝ≥0∞=>a+b)
  · rw [finite_weighted_tsum]
    apply tsum_congr
    intro p
    exact fixed_types_exterior_kernel F g B x R S hR hS j k hj hk f q T p typeGenus typeCusps
  · rw [finite_weighted_tsum]
    apply tsum_congr
    intro p
    exact fixed_types_empty_kernel F g B x R S hR hS j k hj hk f q T p.val p.property typeGenus typeCusps

end WP.V5.Stage1.PairFixedTypes
