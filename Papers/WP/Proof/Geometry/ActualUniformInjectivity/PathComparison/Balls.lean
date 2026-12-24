import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivity
open WP.V5.Geometry.ConformalNormal Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A coordinate disk lies in the ball for the ORIGINAL actual path
infimum. This is a proved geometric inclusion, not a new metric field. -/
theorem original_chart_disk_in_intrinsic_ball (p : FilledPoint C.lift.group) (z0 : ℂ) (r M : ℝ)
    (hr : 0 < r) (hMpos : 0 < M)
    (hD : ∀z : ℂ, ‖z-z0‖ ≤ r → z ∈ (chartAt ℂ p).target)
    (hM : ∀z : ℂ, ‖z-z0‖ ≤ r → pointCoefficient C p z ≤ M) :
    (chartAt ℂ p).symm '' ball z0 r ⊆
      {q | intrinsicEDist (actualWeight C) ((chartAt ℂ p).symm z0) q <
        ENNReal.ofReal (Real.sqrt M*r)} := by
  rintro q ⟨z,hz,rfl⟩
  have hnorm : ‖z-z0‖ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  apply (intrinsicEDist_le_straight_chart C p z0 z r M hD hM hnorm.le).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.sqrt_pos.mpr hMpos) hr)).mpr
  exact mul_lt_mul_of_pos_left hnorm (Real.sqrt_pos.mpr hMpos)

/-- Actual cusp-center disks supply these subballs uniformly BEFORE
all source groups/points. The fixed inner coordinate radius is the only
remaining geometric margin, and no condition u>=0 is introduced. -/
theorem actual_cusp_disk_subballs : ∃m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀R : ℝ, R < fillRadius → ∃eta : ℝ, 0 < eta ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        ∀(c : WP.Geometry.HyperbolicCusps.ParabolicCuspClass C.lift.group)(z0 : ℂ),
          ‖z0‖ ≤ R →
          (chartAt ℂ (newPoint C.lift.group c)).symm '' ball z0 eta ⊆
            {q | intrinsicEDist (actualWeight C)
              ((chartAt ℂ (newPoint C.lift.group c)).symm z0) q < ENNReal.ofReal (Real.sqrt M*eta)} := by
  obtain ⟨m,M,hm,hM,hall⟩ := actual_cusp_stock_windows
  refine ⟨m,M,hm,hM,?_⟩
  intro R hR
  obtain ⟨eta,heta,hwin⟩ := hall R hR
  refine ⟨eta,heta,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  intro c z0 hz0
  exact original_chart_disk_in_intrinsic_ball C (newPoint C.lift.group c) z0 eta M heta hM
    (fun z hz => (hwin Gamma n C c z0 z hz0 hz).1)
    (fun z hz => (hwin Gamma n C c z0 z hz0 hz).2.2)
end WP.V5.Spectral.UniformInjectivityPath
