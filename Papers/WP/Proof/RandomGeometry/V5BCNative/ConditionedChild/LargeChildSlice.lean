import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.SizeConditioning
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.LeafSlices

/-! Exact conditional law of the omitted large actual child, before any
asymptotic. On the true large-child guard its distribution is the SAME
canonical fixed-size pi/2 tree law at m=n-M. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ChildLaw
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem conditionedChild_zero : conditionedChild 0 = 0 := by
  have he : {t : FiniteTree | t.1.numLeaves = 0} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    exact Nat.ne_of_gt t.1.numLeaves_pos
  rw [conditionedChild,he,Measure.restrict_empty,smul_zero]

theorem ordinary_restrict_size_factor (m : ℕ) (hm : 0 < m) :
    ordinaryChildLaw.restrict {t | t.1.numLeaves = m} = ordinaryLeafMass m • conditionedChild m := by
  rw [conditionedChild,smul_smul,
    ENNReal.mul_inv_cancel (ne_of_gt (NativeQ.ordinaryLeafMass_pos m hm)) (ordinaryLeafMass_ne_top m),one_smul]

open Classical in
theorem omitted_large_child_measure (n M : ℕ) :
    ordinaryChildLaw.restrict {t : FiniteTree | t.1.numLeaves + M = n ∧ n/2 < t.1.numLeaves} =
      if n/2 < n-M then ordinaryLeafMass (n-M) • fixedSizeTreeMeasure (Real.pi/2) (n-M) else 0 := by
  rw [large_leaf_slice_set]
  by_cases h : n/2 < n-M
  · rw [if_pos h,if_pos h,ordinary_restrict_size_factor (n-M) (by omega),
      conditionedChild_eq_fixedSize (n-M) (by omega)]
  · rw [if_neg h,if_neg h,Measure.restrict_empty]

end WP.V5.Brownian.BC.ChildLaw
