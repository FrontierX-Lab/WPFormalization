import Papers.WP.Proof.Local.AngularTripleIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualRegularizedPoissonNumerator

/-! Symmetry of the three-angle integral and its exact unweighted value. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def simplexMass (f g h : ℝ → ℝ) :=
  ∫ x in 0..Real.pi, f x * (∫ y in 0..Real.pi-x, g y * h (Real.pi-x-y))

theorem simplexMass_base :
    simplexMass H H H = Real.pi^2 * J1 firstJ₀Zero / firstJ₀Zero :=
  (angular_convolution_three Real.pi).trans besselFlux_pi

theorem simplexMass_inner (f g h : ℝ → ℝ) : simplexMass f g h = simplexMass f h g := by
  unfold simplexMass
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  congr 1
  have he := intervalIntegral.integral_comp_sub_left
    (fun y => g y * h (Real.pi-x-y)) (Real.pi-x) (a := 0) (b := Real.pi-x)
  rw [sub_self,sub_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro y _
  simp [mul_comm]

theorem simplexMass_outer {f g h : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : simplexMass f g h = simplexMass h g f := by
  have he := actual_intervalConvolution_assoc hh hg hf Real.pi_pos.le
  unfold simplexMass
  calc
    _ = ∫ x in 0..Real.pi, (∫ u in 0..Real.pi-x, h (Real.pi-x-u)*g u)*f x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [mul_comm]
      congr 1
      apply intervalIntegral.integral_congr
      intro y _
      exact mul_comm _ _
    _ = _ := he.trans (by
      have ha := intervalIntegral.integral_comp_sub_left
        (fun x => h x * (∫ y in 0..Real.pi-x, g y * f (Real.pi-x-y)))
        Real.pi (a := 0) (b := Real.pi)
      rw [sub_self,sub_zero] at ha
      rw [← ha]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [sub_sub_cancel]
      congr 1
      have hb := intervalIntegral.integral_comp_sub_left
        (fun x => g x * f (y-x)) y (a := 0) (b := y)
      rw [sub_self,sub_zero] at hb
      rw [← hb]
      simp)

end WP.V5.Brownian.StationaryAnalytic
