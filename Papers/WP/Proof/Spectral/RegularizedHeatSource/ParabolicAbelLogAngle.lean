import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelAngleIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The exact logarithmic angle integral occurring in the renormalized
parabolic Abel contribution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set MeasureTheory

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Spectral.ActualTraceDeterministic

/-- The original logarithmic parabolic weight becomes a log-sine under
the physical Abel angular substitution, giving its exact finite part. -/
theorem parabolic_abel_log_angle_integral (u : ℝ) (hu : 0<u) :
    let f (r : ℝ) := Real.cosh (r/2) / √(Real.cosh u-Real.cosh r) *
      (Real.eulerMascheroniConstant+Real.log (2*Real.sinh (r/2)))
    IntegrableOn f (Ioo 0 u) ∧
      (∫ r in Ioo 0 u, f r) =
        (Real.pi/√2)*(Real.eulerMascheroniConstant+Real.log (Real.sinh (u/2))) := by
  intro f
  let S := Real.sinh (u/2)
  let p : ℝ := Real.pi/2
  let w (r : ℝ) := Real.eulerMascheroniConstant+Real.log (2*Real.sinh (r/2))
  let R (t : ℝ) := 2*Real.arsinh (S*Real.sin t)
  have hS : 0<S := Real.sinh_pos_iff.mpr (half_pos hu)
  have hp : 0<p := half_pos Real.pi_pos
  have hLog (t : ℝ) (ht : t∈Ioo (0:ℝ) p) :
      w (R t)=Real.eulerMascheroniConstant+Real.log (2*S)+Real.log (Real.sin t) := by
    have hSin : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by
      dsimp [p]; linarith [Real.pi_pos]))
    have hR : Real.sinh (R t/2)=S*Real.sin t := by
      rw [show R t/2=Real.arsinh (S*Real.sin t) by dsimp [R]; ring,Real.sinh_arsinh]
    unfold w
    rw [hR,←mul_assoc,Real.log_mul (mul_pos (by norm_num) hS).ne' hSin.ne']
    ring
  have hLogI : IntegrableOn (fun t : ℝ => Real.log (Real.sin t)) (Ioo (0:ℝ) p) := by
    have hi := (intervalIntegrable_log_sin (a:=(0:ℝ)) (b:=p)).1
    change Integrable (fun t : ℝ => Real.log (Real.sin t))
      ((volume : Measure ℝ).restrict (Ioo (0:ℝ) p))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hi
  have hConst : IntegrableOn (fun _ : ℝ => Real.eulerMascheroniConstant+Real.log (2*S))
      (Ioo (0:ℝ) p) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hw : IntegrableOn (fun t => w (R t)) (Ioo (0:ℝ) p) :=
    (hConst.add hLogI).congr_fun (fun t ht => (hLog t ht).symm) measurableSet_Ioo
  obtain ⟨hI,hIeq⟩ := abel_weighted_angle_integral u hu w hw
  refine ⟨hI,?_⟩
  rw [hIeq,setIntegral_congr_fun measurableSet_Ioo hLog]
  change √2*(∫ t in Ioo (0:ℝ) p, (fun _ => Real.eulerMascheroniConstant+Real.log (2*S)) t +
    (fun x => Real.log (Real.sin x)) t)=_
  rw [integral_add hConst hLogI,setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal hp.le,restrict_Ioo_eq_restrict_Ioc,
    ←intervalIntegral.integral_of_le hp.le,integral_log_sin_zero_pi_div_two,
    Real.log_mul (by norm_num) hS.ne']
  dsimp only [p,S]
  have hz : 0<√(2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hz.ne']
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

end WP.V5.Stage1.RegularizedHeat
