import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.FiniteBigChild

/-! Measurability of the literal all-red-leaf counts and full-star density.
The count n here includes a possible red leaf in the root blob; it is NOT
the old leaf-rooted coefficient index N=n-1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem measurable_forestLeafCount : Measurable forestLeafCount := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p =>
    redBit p + ∑ j : BlackPort p, (d.2 j).1.numLeaves)
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro j _
  exact measurable_nonrootLeaves.comp ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_completeSideMass : Measurable completeSideMass := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hm : Measurable (fun c : Σ I : BlackPort p, OtherChildren p I =>
      redBit p + ∑ j : OtherPort p c.1, (c.2 j).1.numLeaves) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro I
    change Measurable (fun c : OtherChildren p I => redBit p + ∑ j : OtherPort p I, (c j).1.numLeaves)
    apply Measurable.const_add
    apply Finset.measurable_sum
    intro j _
    exact measurable_nonrootLeaves.comp (measurable_pi_apply j)
  exact hm.comp measurable_snd

theorem measurableSet_forestSize (n : ℕ) : MeasurableSet {d | forestLeafCount d = n} :=
  measurable_forestLeafCount (measurableSet_singleton n)

theorem measurable_rootLikelihood (n : ℕ) : Measurable (rootLikelihood n) := by
  classical
  unfold rootLikelihood
  have hm : Measurable (fun d : CompleteDecoration => n - completeSideMass d) :=
    measurable_const.sub measurable_completeSideMass
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (((measurable_of_countable ordinaryLeafMass).comp hm).const_mul expectedChildren |>.div_const _)
    measurable_const

end WP.V5.Brownian.BC.StarFactor
