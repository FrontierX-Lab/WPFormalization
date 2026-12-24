import Papers.WP.Proof.Local.SamplingCounting.OpenEvaluation
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

theorem compact_inter_subgroup_finite (Gamma : SurfaceGroup) (K : Set PSL2) (hK : IsCompact K) :
    (K ∩ (Gamma.val.group : Set PSL2)).Finite := by
  have hd : IsDiscrete (Gamma.val.group : Set PSL2) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology Gamma.val.group))
  exact (hK.inter_right Gamma.val.closedGroup.isClosed').finite (hd.mono inter_subset_right)

theorem subgroupCounting_compact_lt_top (Gamma : SurfaceGroup) (K : Set PSL2) (hK : IsCompact K) :
    subgroupCounting Gamma.val K < ∞ := by
  have he : subgroupCounting Gamma.val K = Measure.count (K ∩ (Gamma.val.group : Set PSL2)) :=
    Measure.restrict_apply hK.isClosed.measurableSet
  rw [he,Measure.count_apply_finite _ (compact_inter_subgroup_finite Gamma K hK)]
  exact ENNReal.natCast_lt_top _

/-- No uniform mass bound is presumed: the literal fixed-window count is
finite separately at each actual discrete group. -/
theorem windowCounting_isFinite (Gamma : SurfaceGroup) (U : Set PSL2)
    (K : Set PSL2) (hK : IsCompact K) (hUK : U ⊆ K) :
    IsFiniteMeasure ((subgroupCounting Gamma.val).restrict U) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono hUK).trans_lt (subgroupCounting_compact_lt_top Gamma K hK)

/-- Borel finite-measure-valued counts on each fixed PRECOMPACT OPEN window,
derived from open multiplicity and the Pi-system theorem. -/
theorem measurable_windowCounting (U : Set PSL2) (hU : IsOpen U)
    (K : Set PSL2) (hK : IsCompact K) (hUK : U ⊆ K) :
    Measurable (fun Gamma : SurfaceGroup => (subgroupCounting Gamma.val).restrict U) := by
  let GammaFinite : ∀ Gamma : SurfaceGroup,
      IsFiniteMeasure ((subgroupCounting Gamma.val).restrict U) :=
    fun Gamma => windowCounting_isFinite Gamma U K hK hUK
  let := GammaFinite
  refine Measurable.measure_of_isPiSystem (S := {s : Set PSL2 | IsOpen s}) rfl
    isPiSystem_isOpen ?_ ?_
  · intro s hs
    change IsOpen s at hs
    simp only [Measure.restrict_apply hs.measurableSet]
    exact (measurable_subgroupCounting_open (s ∩ U) (hs.inter hU)).comp measurable_subtype_coe
  · simp only [Measure.restrict_apply_univ]
    exact (measurable_subgroupCounting_open U hU).comp measurable_subtype_coe

end WP.V5.Local.SamplingCounting
