import Mathlib

/-! The exact finite-segment second remainder used in the source phase.
This is a direct application of the proved fundamental theorem of calculus
and integration by parts, without a phase or remainder bound premise. -/
noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

lemma complex_segment_derivative (S : ℂ → ℂ) (a u : ℂ) (t : ℝ)
    (hS : AnalyticAt ℂ S (a+(t:ℂ)*u)) :
    HasDerivAt (fun s : ℝ => S (a+(s:ℂ)*u)) (u*deriv S (a+(t:ℂ)*u)) t := by
  have hc := hS.differentiableAt.hasDerivAt.comp (t:ℂ)
    ((hasDerivAt_const (t:ℂ) a).add ((hasDerivAt_id (t:ℂ)).mul_const u))
  have hc' : HasDerivAt (fun s : ℂ => S (a+s*u)) (u*deriv S (a+(t:ℂ)*u)) (t:ℂ) := by
    convert hc using 1 <;> simp [Function.comp_def,mul_comm]
  exact hc'.comp_ofReal

lemma complex_segment_second_integral (S : ℂ → ℂ) (a z : ℂ)
    (hS : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ S (a+(t:ℂ)*(z-a))) :
    S z-S a-(z-a)*deriv S a =
      (z-a)^2*∫ t : ℝ in (0)..1,
        ((1-t:ℝ):ℂ)*iteratedDeriv 2 S (a+(t:ℂ)*(z-a)) := by
  let u : ℂ := z-a
  let f : ℝ → ℂ := fun t => S (a+(t:ℂ)*u)
  let df : ℝ → ℂ := fun t => u*deriv S (a+(t:ℂ)*u)
  let ddf : ℝ → ℂ := fun t => u^2*iteratedDeriv 2 S (a+(t:ℂ)*u)
  let w : ℝ → ℂ := fun t => ((1-t:ℝ):ℂ)
  have hI : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
  have hf (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f (df t) t :=
    complex_segment_derivative S a u t (hS t (by simpa only [hI] using ht))
  have hdf (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt df (ddf t) t := by
    have hd := (complex_segment_derivative (deriv S) a u t
      (hS t (by simpa only [hI] using ht)).deriv).const_mul u
    convert hd using 1
    dsimp [ddf]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    ring
  have hw (t : ℝ) : HasDerivAt w (-1:ℂ) t := by
    have hd := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).ofReal_comp
    simpa only [Pi.sub_apply,id_eq,zero_sub,Complex.ofReal_neg,Complex.ofReal_one] using hd
  have hc2 : ContinuousOn ddf (uIcc (0:ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (iteratedDeriv 2 S) (a+(t:ℂ)*u) :=
      by simpa only [iteratedDeriv_eq_iterate,u] using
        ((hS t (by simpa only [hI] using ht)).iterated_deriv 2).continuousAt
    have hl : ContinuousAt (fun s : ℝ => a+(s:ℂ)*u) t := by fun_prop
    exact ((hc.comp (f := fun s : ℝ => a+(s:ℂ)*u) hl).const_mul (u^2)).continuousWithinAt
  have hi1 : IntervalIntegrable df volume 0 1 := (HasDerivAt.continuousOn hdf).intervalIntegrable
  have hi2 : IntervalIntegrable ddf volume 0 1 := hc2.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi1
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (HasDerivAt.continuousOn (fun t _ => hw t)) (HasDerivAt.continuousOn hdf)
    (fun t _ => hw t) (fun t ht => hdf t (by
      have ht' : t ∈ Ioo (0:ℝ) 1 := by simpa using ht
      rw [hI]; exact ⟨ht'.1.le,ht'.2.le⟩))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-1:ℂ)) volume 0 1) hi2
  have hfactor : (∫ t : ℝ in (0)..1, w t*ddf t) =
      u^2*∫ t : ℝ in (0)..1, w t*iteratedDeriv 2 S (a+(t:ℂ)*u) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [ddf]
    ring
  rw [hfactor,intervalIntegral.integral_const_mul,hFTC] at hparts
  dsimp [f,df,w] at hparts
  norm_num only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_zero,sub_self,
    sub_zero,zero_mul,one_mul,add_zero] at hparts
  have hza : a+1*u=z := by dsimp [u]; ring
  simp only [one_mul] at hza
  rw [hza] at hparts
  dsimp [u] at hparts
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -hparts

end WP.Analysis.V5
