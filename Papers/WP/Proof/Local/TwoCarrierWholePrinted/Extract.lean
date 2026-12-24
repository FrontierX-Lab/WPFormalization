import Papers.WP.Proof.Local.TwoCarrierWholePrinted.Allocation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairWhole
open WP.External WP.Critical WP.V5.Local WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.SourceUnbox WP.V5.GenuineChildCut WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.JointPositiveKernel

private theorem zero_double_block (s t:Finset ℕ)(c:ℕ→ℕ→ℝ≥0∞)
    (O E:ℕ→ℕ→ℝ≥0∞)(k1 k2:ℕ)(hm1:k1∈s)(hm2:k2∈t)(hc:c k1 k2≠0)
    (hz:(∑a∈s,∑b∈t,c a b*(O a b+E a b))=0):O k1 k2=0 ∧ E k1 k2=0:=by
  have h1: (∑b∈t,c k1 b*(O k1 b+E k1 b))=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>bot_le)).mp hz k1 hm1
  have h2:c k1 k2*(O k1 k2+E k1 k2)=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>bot_le)).mp h1 k2 hm2
  exact add_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc)

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {g n r M k1 k2:ℕ}(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)
 (hm1:k1∈Finset.range (M+3))(hm2:k2∈Finset.range (M+3))
 (hz:fullAllocationSum F g n r M x R S hR hS j k hj hk f q=0)

include hm1 hm2 hz in
/-- A zero COMPLETE nonnegative allocation sum forces each original
exterior code kernel to be zero. No cardinal bound replaces its weight. -/
theorem exterior_kernel_zero_of_allocation_zero
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge)):
    admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q=0:=by
  let O:ℕ→ℕ→ℝ≥0∞:=fun k1 k2=>∑'p:SlotPattern (k1+k2),
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q
  let E:ℕ→ℕ→ℝ≥0∞:=fun k1 k2=>∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,
    ∑'cs:Fin n→Fin 2,∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
      emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q
  have hc:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹≠0:=by
    rw [ne_eq,ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hh:=zero_double_block (Finset.range (M+3)) (Finset.range (M+3))
    (fun a b=>((a.factorial:ℝ≥0∞)*(b.factorial:ℝ≥0∞))⁻¹) O E k1 k2 hm1 hm2 hc hz
  exact ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp hh.1 p) a) e

include hm1 hm2 hz in
/-- The genuine no-exterior code is extracted from the SAME complete
allocation sum with both independent genus indices retained. -/
theorem empty_kernel_zero_of_allocation_zero
    (p:EmptyPatternIndex (k1+k2))(h0 h1:ℕ)(cs:Fin n→Fin 2)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p.val))):
    emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q=0:=by
  let O:ℕ→ℕ→ℝ≥0∞:=fun k1 k2=>∑'p:SlotPattern (k1+k2),
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q
  let E:ℕ→ℕ→ℝ≥0∞:=fun k1 k2=>∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,
    ∑'cs:Fin n→Fin 2,∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
      emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q
  have hc:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹≠0:=by
    rw [ne_eq,ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hh:=zero_double_block (Finset.range (M+3)) (Finset.range (M+3))
    (fun a b=>((a.factorial:ℝ≥0∞)*(b.factorial:ℝ≥0∞))⁻¹) O E k1 k2 hm1 hm2 hc hz
  exact ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp
    (ENNReal.tsum_eq_zero.mp (ENNReal.tsum_eq_zero.mp hh.2 p) h0) h1) cs) e

end WP.V5.Stage1.PairWhole
