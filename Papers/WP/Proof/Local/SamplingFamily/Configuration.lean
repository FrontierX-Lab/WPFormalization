import Papers.WP.Proof.Local.SamplingCounting.Primitive
import Papers.WP.Proof.Local.SamplingBorel.Frame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial

/-- The original finite configuration measure is literally ambient counting
measure restricted to its actual finite set of atoms. -/
theorem countingMeasure_eq_restrict (q : Configuration PSL2) :
    q.countingMeasure = Measure.count.restrict (q.atoms : Set PSL2) := by
  classical
  ext s hs
  rw [Configuration.countingMeasure,Measure.finsetSum_apply,Measure.restrict_apply hs]
  simp only [Measure.dirac_apply' _ hs]
  have he : s ∩ (q.atoms : Set PSL2) = (q.atoms.filter (fun a => a ∈ s) : Set PSL2) := by
    ext a
    simp only [Finset.mem_coe,Finset.mem_filter,mem_inter_iff]
    exact and_comm
  rw [he,Measure.count_apply_finset]
  simp only [Set.indicator_apply,Pi.one_apply]
  rw [Finset.sum_boole]

/-- SAME primitive-window measure, with no replacement configuration. -/
theorem primitiveConfigurationExact_countingMeasure (Gamma : SurfaceGroup) (R : ℝ) :
    (primitiveConfigurationExact Gamma R).countingMeasure = primitiveCountingMeasure Gamma.val.group R := by
  rw [countingMeasure_eq_restrict]
  congr 1
  ext a
  exact mem_primitiveConfigurationExact Gamma R a

end WP.V5.Local.SamplingFamily
