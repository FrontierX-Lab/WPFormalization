import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualTransitionMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualSpineProbabilities
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Joint Borel measurability of the ORIGINAL literal transition density and
its ORIGINAL restricted-Lebesgue measure. No alternate kernel is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.SpineKernel
open Set MeasureTheory
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot

lemma transition_inner_primitive_of_le (θ:SpineType) (b:ℝ) (hb:b≤Real.pi) :
    (∫a in Icc (max 0 (θ.val-b)) (Real.pi-b),Fcrit a)=
      actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ.val-b)) := by
  have hle:max 0 (θ.val-b)≤Real.pi-b:=max_le (by linarith) (by linarith [θ.property.2])
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hle,actual_F_integral_sub]

lemma transition_density_formula_all (θ:SpineType) (b:ℝ) :
    spineTransitionDensity θ.val b=
      if b≤Real.pi then (2/H θ.val)*(H b*
        (actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ.val-b)))) else 0 := by
  by_cases hb:b≤Real.pi
  · rw [ite_eq_left hb]
    unfold spineTransitionDensity
    rw [transition_inner_primitive_of_le θ b hb]
    ring
  · rw [ite_eq_right hb]
    unfold spineTransitionDensity
    have he:Icc (max 0 (θ.val-b)) (Real.pi-b)=∅:=
      Icc_eq_empty_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    rw [he,setIntegral_empty,mul_zero]

lemma transition_primitive_formula_continuous :
    Continuous (fun q:SpineType×ℝ=>(2/H q.1.val)*(H q.2*
      (actualFPrimitive (Real.pi-q.2)-actualFPrimitive (max 0 (q.1.val-q.2))))) := by
  have hH:=actual_H_continuous
  have hA:=actualFPrimitive_continuous
  have hd:Continuous (fun q:SpineType×ℝ=>2/H q.1.val):=
    continuous_const.div (hH.comp (continuous_subtype_val.comp continuous_fst))
      (fun q=>(criticalH_native_pos q.1.val q.1.property).ne')
  apply hd.mul
  fun_prop

lemma measurable_spineTransitionDensity :
    Measurable (fun q:SpineType×ℝ=>spineTransitionDensity q.1.val q.2) := by
  have he:(fun q:SpineType×ℝ=>spineTransitionDensity q.1.val q.2)=
      (fun q:SpineType×ℝ=>if q.2≤Real.pi then (2/H q.1.val)*(H q.2*
        (actualFPrimitive (Real.pi-q.2)-actualFPrimitive (max 0 (q.1.val-q.2)))) else 0):=
    funext (fun q=>transition_density_formula_all q.1 q.2)
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    transition_primitive_formula_continuous.measurable measurable_const

lemma measurable_spineTransitionMeasure : Measurable spineTransitionMeasure := by
  exact measurable_withDensity measurable_spineTransitionDensity.ennreal_ofReal

end WP.V5.Brownian.SpineKernel
