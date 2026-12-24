import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Expressions
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.EmptyFold
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.ExteriorFold

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- The complete original edge rank/r! sum is exactly ONE canonical
physical vector, with BOTH root-type conditions retained. -/
theorem exterior_ordered_to_canonical (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedExteriorIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q)=
    canonicalExteriorIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  simpa only [orderedExteriorIntegral,canonicalExteriorIntegral,tsum_fintype,exterior_matches] using
    typed_exterior_bounded_rank_integrals F g M n (k1:=k1) (k2:=k2) tg ta W R S hR hS j k hj hk f q

/-- The no-exterior branch receives its own exact normalization. -/
theorem empty_ordered_to_canonical (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedEmptyIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q)=
    canonicalEmptyIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  simpa only [orderedEmptyIntegral,canonicalEmptyIntegral,tsum_fintype,empty_matches] using
    typed_empty_bounded_rank_integrals F g M n (k1:=k1) (k2:=k2) tg ta W R S hR hS j k hj hk f q

/-- The two root slot factorials remain exactly once after the common
physical edge factorial is cancelled, including r=0. -/
theorem full_ordered_to_canonical (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedAllocationIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q)=
    canonicalAllocationIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  unfold orderedAllocationIntegral canonicalAllocationIntegral
  calc
    _=((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
        (orderedExteriorIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q+
         orderedEmptyIntegral F g n r M k1 k2 tg ta W R S hR hS j k hj hk f q):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      exact mul_left_comm _ _ _
    _=_:=by
      apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (fun a b:ℝ≥0∞=>a+b)
        (exterior_ordered_to_canonical F g n M k1 k2 tg ta W R S hR hS j k hj hk f q)
        (empty_ordered_to_canonical F g n M k1 k2 tg ta W R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairTypedEdges
