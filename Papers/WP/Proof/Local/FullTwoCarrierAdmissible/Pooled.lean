import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Split
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyPooled
import Papers.WP.Proof.Local.TwoCarrierExactWP.KernelGuard

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.Critical WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.CutEdgeReindex
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair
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

/-- Exact full catalogue pooling, including the independent TWO-genus
no-exterior branch. The original actual cut weights and orientations are
retained; no gLarge hypothesis or discarded small-genus term remains. -/
theorem actual_full_admissible_pooled_exact
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'p:FullSlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:FullMatching (T.cut o) (rho 0) (rho 1) p,
          fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q))=
    (∑'p:SlotPattern (k1+k2),
      ∑'a:(Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),
        admissiblePositiveKernel F g B p a e x R S hR hS j k hj hk f q)+
    (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
        emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g B x R S hR hS j k hj hk f q):=by
  have hsplit (o:T.Orbit g n r):
      (∑'p:FullSlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:FullMatching (T.cut o) (rho 0) (rho 1) p,
          fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q)=
      (∑'p:SlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:WP.V5.Stage1.JointMatching.NormalMatching (T.cut o) (rho 0) (rho 1) p,
          admissiblePositiveKernel F g B p (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1 x R S hR hS j k hj hk f q)+
      (∑'p:EmptyPatternIndex (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:EmptyMatching (T.cut o) (rho 0) (rho 1) p.val p.property,
          emptyAdmissiblePositiveKernel F p.val p.property ((T.cut o).genus (rho 0)) ((T.cut o).genus (rho 1))
            N.1 N.2.1 g B x R S hR hS j k hj hk f q):=by
    rw [ENNReal.tsum_comm]
    simp_rw [full_kernel_code_split F]
    rw [ENNReal.tsum_add]
    exact congrArg₂ (fun a b:ℝ≥0∞=>a+b) ENNReal.tsum_comm ENNReal.tsum_comm
  simp_rw [hsplit,mul_add]
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (fun a b:ℝ≥0∞=>a+b)
  · rw [finite_weighted_tsum]
    apply tsum_congr
    intro p
    exact WP.V5.Stage1.TwoCarrierExactWP.actual_pooled_kernel_exact T F B p x R S hR hS j k hj hk f q
  · rw [finite_weighted_tsum]
    apply tsum_congr
    intro p
    exact actual_empty_admissible_pooled_exact F p.val p.property g B x R S hR hS j k hj hk f q T

end WP.V5.Stage1.FullPairAdmissible
