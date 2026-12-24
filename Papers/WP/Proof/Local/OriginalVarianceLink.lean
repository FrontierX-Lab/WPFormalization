import Papers.WP.Proof.Local.OriginalStrictJoint

/-! Relate the variance of a single Kesten block to the two published scaling constants. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open WP Common StarFactor SourceTail CoefficientRoot VertexRoot FiniteForestCoding
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot WPQStarClassCoupling
open OrdinarySpatialCylinder WP.V5.Brownian.AnalyticClosure

def spineVariance : ℝ :=
  8 * Real.pi ^ 2 * J1 firstJ₀Zero / (3 * firstJ₀Zero * |Real.cos firstJ₀Zero|)

def blockMoment : ℝ :=
  8 * Real.pi ^ 2 * J1 firstJ₀Zero / (3 * firstJ₀Zero * J0 (firstJ₀Zero / 2) ^ 2)

theorem spineVariance_pos : 0 < spineVariance := by
  have hJ := actual_J1_pos_to_firstZero _ ⟨firstJ0Zero_pos,le_rfl⟩
  have hc := abs_pos.mpr StationaryAnalytic.actual_cos_first_zero_neg.ne
  have ht := firstJ0Zero_pos
  unfold spineVariance
  positivity

theorem blockMoment_eq_length_mul :
    blockMoment = actualBlackMutantPhysicalLengthMean * spineVariance := by
  obtain ⟨S⟩ := sourceFamily_nonempty
  have hc := abs_pos.mpr StationaryAnalytic.actual_cos_first_zero_neg.ne
  have hj : 0 < J0 (firstJ₀Zero/2) := by
    have hArg : (Real.pi / 2) ∈ Ico 0 Real.pi :=
      ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
    have hh := criticalH_native_pos _ hArg
    simpa [H, show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
      using hh
  rw [blockMoment,actualBlackMutantPhysicalLengthMean_eq_bessel S,spineVariance]
  field_simp [hc.ne',hj.ne',firstJ0Zero_pos.ne']

theorem block_equiv_variance : sigmaSq = blockMoment ↔ varianceRatio = spineVariance := by
  rw [blockMoment_eq_length_mul,varianceRatio,div_eq_iff mean_pos.ne',mul_comm]

theorem labelRatio_eq_scale_iff :
    labelRatio = 2 * cWP ↔ sigmaSq = blockMoment := by
  have hp : 0 < 3 * firstJ₀Zero := mul_pos (by norm_num) firstJ0Zero_pos
  have hs : 0 < 2 * cWP := by unfold cWP; positivity
  have ha : 0 ≤ labelRatio := Real.sqrt_nonneg _
  have hc := abs_pos.mpr StationaryAnalytic.actual_cos_first_zero_neg.ne
  have hj := actual_J1_pos_to_firstZero _ ⟨firstJ0Zero_pos,le_rfl⟩
  have he : (2 * cWP)^2 = spineVariance * originalBCContourHeightScale := by
    rw [cWP,mul_pow,div_pow,Real.sq_sqrt hp.le,spineVariance,originalBCContourHeightScale]
    field_simp [hc.ne',hj.ne',firstJ0Zero_pos.ne']
    ring
  rw [← sq_eq_sq₀ ha hs.le,labelRatio_sq,he,
    mul_left_inj' originalBCContourHeightScale_pos.ne',block_equiv_variance]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
