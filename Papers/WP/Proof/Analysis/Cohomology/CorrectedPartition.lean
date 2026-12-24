import Papers.WP.Proof.Analysis.Cohomology.OverlapDensity
import Papers.WP.Proof.Analysis.Cohomology.CurvaturePairing

/-! Adjust the two actual compact chart pieces by an overlap-supported unit
integral density so that both pieces separately have integral zero. -/
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open ProjectiveDeRham ProjectiveStokes MeasureTheory
open scoped ContDiff

 def finiteChartDensity (w : atlasForms 2) (z : ℂ) : ℂ := finiteCutoff z • formDensity w false z
 def infinityChartDensity (w : atlasForms 2) (z : ℂ) : ℂ := infinityCutoff z • formDensity w true z
 def finiteMass (w : atlasForms 2) : ℂ := ∫ z : ℂ, finiteChartDensity w z

 theorem finiteChartDensity_smooth (w : atlasForms 2) : ContDiff ℝ ∞ (finiteChartDensity w) :=
  finiteCutoff_smooth.smul (formDensity_smooth w false)
 theorem infinityChartDensity_smooth (w : atlasForms 2) : ContDiff ℝ ∞ (infinityChartDensity w) :=
  infinityCutoff_smooth.smul (formDensity_smooth w true)
 theorem finiteChartDensity_compact (w : atlasForms 2) : HasCompactSupport (finiteChartDensity w) :=
  finiteCutoff_compact.smul_right
 theorem infinityChartDensity_compact (w : atlasForms 2) : HasCompactSupport (infinityChartDensity w) :=
  infinityCutoff_compact.smul_right

 def correctedFiniteDensity (w : atlasForms 2) (z : ℂ) : ℂ :=
  finiteChartDensity w z - unitDensity z • finiteMass w
 def correctedInfinityDensity (w : atlasForms 2) (z : ℂ) : ℂ :=
  infinityChartDensity w z + inverseUnitDensity z • finiteMass w

 theorem correctedFiniteDensity_smooth (w : atlasForms 2) : ContDiff ℝ ∞ (correctedFiniteDensity w) :=
  (finiteChartDensity_smooth w).sub (unitDensity_smooth.smul contDiff_const)
 theorem correctedInfinityDensity_smooth (w : atlasForms 2) : ContDiff ℝ ∞ (correctedInfinityDensity w) :=
  (infinityChartDensity_smooth w).add (inverseUnitDensity_smooth.smul contDiff_const)
 theorem correctedFiniteDensity_compact (w : atlasForms 2) : HasCompactSupport (correctedFiniteDensity w) :=
  (finiteChartDensity_compact w).sub unitDensity_compact.smul_right
 theorem correctedInfinityDensity_compact (w : atlasForms 2) : HasCompactSupport (correctedInfinityDensity w) :=
  (infinityChartDensity_compact w).add inverseUnitDensity_compact.smul_right

 theorem correctedFiniteDensity_integral (w : atlasForms 2) :
    (∫ z : ℂ, correctedFiniteDensity w z) = 0 := by
  change (∫ z : ℂ, finiteChartDensity w z - unitDensity z • finiteMass w) = 0
  have hi : Integrable (finiteChartDensity w) := finiteDensity_integrable w
  rw [integral_sub hi
    ((unitDensity_smooth.continuous.integrable_of_hasCompactSupport unitDensity_compact).smul_const _),
    integral_smul_const, unitDensity_integral, one_smul]
  exact sub_self _

 theorem correctedInfinityDensity_integral (w : atlasForms 2) (hw : projectiveIntegral w = 0) :
    (∫ z : ℂ, correctedInfinityDensity w z) = 0 := by
  change (∫ z : ℂ, infinityChartDensity w z + inverseUnitDensity z • finiteMass w) = 0
  have hi : Integrable (infinityChartDensity w) := infinityDensity_integrable w
  rw [integral_add hi
    ((inverseUnitDensity_smooth.continuous.integrable_of_hasCompactSupport inverseUnitDensity_compact).smul_const _),
    integral_smul_const, inverseUnitDensity_integral, one_smul]
  change finiteMass w + (∫ z : ℂ, infinityChartDensity w z) = 0 at hw
  exact (add_comm _ _).trans hw

 theorem chartDensity_partition (w : atlasForms 2) (z : ℂ) (hz : z ≠ 0) :
    finiteChartDensity w z + inverseJacobian z • infinityChartDensity w z⁻¹ = formDensity w false z := by
  rw [inverseJacobian_norm]
  change finiteCutoff z • formDensity w false z +
    (‖z‖⁻¹ ^ 4 : ℝ) • (infinityCutoff z⁻¹ • formDensity w true z⁻¹) = _
  rw [smul_comm (‖z‖⁻¹ ^ 4) (infinityCutoff z⁻¹), ← formDensity_overlap w z hz,
    ← add_smul, partition_on_overlap z hz, one_smul]

 theorem correctedDensity_partition (w : atlasForms 2) (z : ℂ) (hz : z ≠ 0) :
    correctedFiniteDensity w z + inverseJacobian z • correctedInfinityDensity w z⁻¹ = formDensity w false z := by
  change (finiteChartDensity w z - unitDensity z • finiteMass w) + inverseJacobian z •
    (infinityChartDensity w z⁻¹ + inverseUnitDensity z⁻¹ • finiteMass w) = _
  rw [smul_add, smul_smul, inverseUnitDensity_pullback z hz]
  calc
    _ = finiteChartDensity w z + inverseJacobian z • infinityChartDensity w z⁻¹ := by abel
    _ = _ := chartDensity_partition w z hz

end WP.Geometry.ProjectiveH2Construction
