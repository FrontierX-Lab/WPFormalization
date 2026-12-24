import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal
namespace WP.V5.Stage1.CuspPartitionArea
open WP.Geometry.HyperbolicModel

/-- A genuine unfolding identity for the SAME actual orbit-surface area.
The generic partition hypothesis is discharged for the concrete cusp weight
in the following source; it is not a new surface-interface field. -/
theorem actual_orbit_partition_lintegral
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (w : ℍ → ℝ≥0∞) (hw : Measurable w)
    (hpart : ∀ z : ℍ, ∑' gamma : Gamma, w (gamma • z) = 1)
    (g : OrbitSurface Gamma → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℍ, w z * g (OrbitSurface.projection Gamma z)) =
      ∫⁻ q : OrbitSurface Gamma, g q ∂(OrbitSurface.area Gamma) := by
  let D := OrbitSurface.fundamentalDomain Gamma
  have hm (gamma : Gamma) : Measurable
      (fun z : ℍ => w (gamma • z) * g (OrbitSurface.projection Gamma z)) :=
    (hw.comp (measurable_const_smul gamma)).mul (hg.comp (OrbitSurface.measurable_projection Gamma))
  calc
    _ = ∑' gamma : Gamma, ∫⁻ z in D,
        w (gamma • z) * g (OrbitSurface.projection Gamma z) := by
      rw [(OrbitSurface.isFundamentalDomain Gamma).lintegral_eq_tsum'']
      apply tsum_congr
      intro gamma
      simp only [OrbitSurface.projection_smul, D]
    _ = ∫⁻ z in D, ∑' gamma : Gamma,
        w (gamma • z) * g (OrbitSurface.projection Gamma z) :=
      (lintegral_tsum (fun gamma => (hm gamma).aemeasurable)).symm
    _ = ∫⁻ z in D, g (OrbitSurface.projection Gamma z) := by
      apply lintegral_congr
      intro z
      rw [ENNReal.tsum_mul_right, hpart z, one_mul]
    _ = _ := by
      rw [OrbitSurface.area, OrbitSurface.areaFrom,
        lintegral_map hg (OrbitSurface.measurable_projection Gamma)]

end WP.V5.Stage1.CuspPartitionArea
