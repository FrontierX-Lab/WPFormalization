import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.SizeMeasurable

/-! Exact integration of the omitted large ordinary pi/2 child. No asymptotic
and no normalizer estimate is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

open Classical in
def sideLikelihood (n : ℕ) (d : CompleteDecoration) : ℝ≥0∞ :=
  if n/2 < n - completeSideMass d then ordinaryLeafMass (n-completeSideMass d) else 0

theorem measurable_sideLikelihood (n : ℕ) : Measurable (sideLikelihood n) := by
  classical
  unfold sideLikelihood
  have hm : Measurable (fun d : CompleteDecoration => n - completeSideMass d) :=
    measurable_const.sub measurable_completeSideMass
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    ((measurable_of_countable ordinaryLeafMass).comp hm) measurable_const

theorem large_leaf_slice_set (n M : ℕ) :
    {t : FiniteTree | t.1.numLeaves + M = n ∧ n/2 < t.1.numLeaves} =
      if n/2 < n-M then {t : FiniteTree | t.1.numLeaves = n-M} else ∅ := by
  classical
  by_cases h : n/2 < n-M
  · rw [if_pos h]
    ext t
    simp only [Set.mem_setOf_eq]
    omega
  · rw [if_neg h]
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_and]
    omega

theorem ordinaryChild_large_leaf_slice (n M : ℕ) :
    ordinaryChildLaw {t : FiniteTree | t.1.numLeaves + M = n ∧ n/2 < t.1.numLeaves} =
      if n/2 < n-M then ordinaryLeafMass (n-M) else 0 := by
  classical
  rw [large_leaf_slice_set]
  by_cases h : n/2 < n-M <;> simp [h,ordinaryLeafMass]

theorem rootLikelihood_eq (n : ℕ) (d : CompleteDecoration) :
    rootLikelihood n d = expectedChildren * sideLikelihood n d / rootNormalizer n := by
  classical
  unfold rootLikelihood sideLikelihood
  split_ifs <;> simp

end WP.V5.Brownian.BC.StarFactor
