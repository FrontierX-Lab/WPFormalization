import Papers.WP.Proof.Local.FullTwoCarrierPhysical.Expressions
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyFold
import Papers.WP.Proof.Local.TwoRootKernelLimit.Physical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- The original finite edge-rank/r! sum is exactly ONE canonical
exterior allocation integral, by the already-proved physical edge transport. -/
theorem exterior_ordered_to_canonical (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedExteriorIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q)=
      canonicalExteriorIntegral F g n M k1 k2 W R S hR hS j k hj hk f q:=by
  simpa only [orderedExteriorIntegral,canonicalExteriorIntegral,tsum_fintype] using
    WP.V5.Stage1.PairKernelLimit.original_bounded_rank_integrals F g M n (k1:=k1) (k2:=k2)
      W R S hR hS j k hj hk f q

/-- The complete genuine empty-complement branch has the SAME exact
rank normalization, including all original genera and cusp labels. -/
theorem empty_ordered_to_canonical (g n M k1 k2:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedEmptyIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q)=
      canonicalEmptyIntegral F g n M k1 k2 W R S hR hS j k hj hk f q:=by
  exact empty_bounded_rank_integrals F g M n (k1:=k1) (k2:=k2) W R S hR hS j k hj hk f q

/-- Full all-branch physical edge normalization. The two root slot
factorials stay separate; the original edge r! cancels exactly once. -/
theorem full_ordered_to_canonical (g n M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      orderedAllocationIntegral F g n r M W R S hR hS j k hj hk f q)=
      canonicalAllocationIntegral F g n M W R S hR hS j k hj hk f q:=by
  unfold orderedAllocationIntegral canonicalAllocationIntegral
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k2 _hk2
  calc
    _=((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
        (orderedExteriorIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q+
         orderedEmptyIntegral F g n r M k1 k2 W R S hR hS j k hj hk f q):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      exact mul_left_comm _ _ _
    _=_:=by
      apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (fun a b:ℝ≥0∞=>a+b)
        (exterior_ordered_to_canonical F g n M k1 k2 W R S hR hS j k hj hk f q)
        (empty_ordered_to_canonical F g n M k1 k2 W R S hR hS j k hj hk f q)

end WP.V5.Stage1.FullPairPhysical
