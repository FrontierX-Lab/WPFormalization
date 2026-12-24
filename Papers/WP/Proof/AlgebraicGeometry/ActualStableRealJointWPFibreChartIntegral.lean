import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreChartDensity

/-! The weighted disk integral equals one half of its measured orbit integral. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ
local notation "O" => oldPoint Γ
local notation "μ" => OrbitSurface.area Γ
local notation "U" => OpenPartialHomeomorph (FilledPoint Γ) ℂ

variable (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ)


theorem chartDensity_measurable (he : ∀ z ∈ e.target, Immerses Γ e.symm z) :
    AEMeasurable (chartDensity e) (volume.restrict e.target) := by
  rw [← Measure.restrict_congr_set (chartOrdinary_ae e)]
  apply ContinuousOn.aemeasurable _ (chartOrdinary_open e).measurableSet
  intro z hz
  obtain ⟨a,ha⟩ := regular_area (he z hz.1) hz.2
  have h := ha.self_of_nhds
  have hc : ContinuousAt (fun w => Complex.normSq (deriv a w) / (a w).im ^ 2) z :=
    (Complex.continuous_normSq.continuousAt.comp h.1.deriv.continuousAt).div
      ((Complex.continuous_im.continuousAt.comp h.1.continuousAt).pow 2)
      (pow_ne_zero 2 h.2.2.1.1.ne')
  apply ContinuousAt.continuousWithinAt
  apply (ENNReal.continuous_ofReal.continuousAt.comp hc).congr
  filter_upwards [ha] with w hw
  change ENNReal.ofReal (_ / _) = ENNReal.ofReal _
  rw [← hw.2.2.1.2.2,mul_div_cancel_right₀ _ (pow_ne_zero 2 hw.2.2.1.1.ne')]

theorem chartMass_integral (he : ∀ z ∈ e.target, Immerses Γ e.symm z)
    {w : ℂ → ℝ} (hw : Continuous w) (ht : ∀ z, w z ≠ 0 → z ∈ e.target) :
    (∫ z, w z * Real.exp (areaLog e.symm z)) =
      (∫ p in projectedSet e, w (projectedChart e p) ∂μ) / 2 := by
  have hm := (projected_continuous e).aemeasurable
    («μ» := μ) (projected_open e).measurableSet
  have hd : ∀ᵐ z ∂(volume.restrict e.target), chartDensity e z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← integral_map hm hw.aestronglyMeasurable]
  change _ = (∫ z, w z ∂(chartMass e)) / 2
  rw [chartMass_density e he,
    integral_withDensity_eq_integral_toReal_smul₀ (chartDensity_measurable e he) hd]
  have hv (z : ℂ) :
      (chartDensity e z).toReal • w z = 2 * (w z * Real.exp (areaLog e.symm z)) := by
    rw [chartDensity, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    ring
  simp only [hv]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · ring
  · intro z hz
    rw [show w z = 0 from Classical.byContradiction fun h => hz (ht z h), zero_mul]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
