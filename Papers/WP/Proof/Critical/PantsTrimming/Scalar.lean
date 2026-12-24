import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsBoundary
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped ENNReal Topology
namespace WP.V5.Stage1.PantsTrimming
open Set MeasureTheory

/-- The literal original compact physical-waist intensity mass. -/
def mass (c L:ℝ):ℝ:=∫s in Ioc 0 L,c^2/(8*Real.pi^2)*Real.sinh (s/2)

theorem mass_nonneg (c L:ℝ) : 0 ≤ mass c L := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by linarith [hs.1]))

theorem mass_zero (c:ℝ) : mass c 0=0 := by simp [mass]

/-- Genuine source O_c(d^2), not merely a bounded density O(d) estimate. -/
theorem mass_quadratic_bound (c d:ℝ)(hd:0≤d)(hd1:d≤1) :
    mass c d≤(c^2/(8*Real.pi^2)*Real.exp (1/2:ℝ))*d^2 := by
  have hcont:Continuous (fun s:ℝ=>c^2/(8*Real.pi^2)*Real.sinh (s/2)):=by fun_prop
  have hInt:IntegrableOn (fun s:ℝ=>c^2/(8*Real.pi^2)*Real.sinh (s/2)) (Ioc 0 d) volume:=
    hcont.integrableOn_Icc.mono_set (Ioc_subset_Icc_self: Ioc (0:ℝ) d⊆Icc 0 d)
  have hConst:IntegrableOn (fun _:ℝ=>c^2/(8*Real.pi^2)*(d*Real.exp (1/2:ℝ))) (Ioc 0 d):=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h:=setIntegral_mono_on hInt hConst measurableSet_Ioc (fun s hs=>by
    have hsd:s/2≤d:=by linarith [hs.2]
    have hs1:s/2≤(1/2:ℝ):=by linarith [hs.2]
    have hExp:Real.exp (s/2)≤Real.exp (1/2:ℝ):=Real.exp_le_exp.mpr hs1
    have hSinh:Real.sinh (s/2)≤d*Real.exp (1/2:ℝ):=
      (WP.RandomGeometry.pants_sinh_le_mul_exp (s/2)).trans
        (mul_le_mul hsd hExp (Real.exp_pos _).le hd)
    exact mul_le_mul_of_nonneg_left hSinh (by positivity))
  calc
    mass c d≤∫_s:ℝ in Ioc 0 d,c^2/(8*Real.pi^2)*(d*Real.exp (1/2:ℝ)):=h
    _=(c^2/(8*Real.pi^2)*Real.exp (1/2:ℝ))*d^2:=by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hd,sub_zero,smul_eq_mul]
      ring

end WP.V5.Stage1.PantsTrimming
