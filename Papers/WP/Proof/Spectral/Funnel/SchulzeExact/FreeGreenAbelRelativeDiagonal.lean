import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeGreenAbelTransverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! The exact physical diagonal limit of the original free Green difference
is the transverse Abel integral at zero radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem sinh_le_sinh_greenAbelTransverseDistance (r x : ℝ) (hr : 0 ≤ r) (hx : 0 < x) :
    Real.sinh r ≤ Real.sinh (greenAbelTransverseDistance r x) := by
  apply Real.sinh_le_sinh.mpr
  apply (Real.cosh_strictMonoOn.le_iff_le hr (greenAbelTransverseDistance_pos r x hx).le).mp
  rw [greenAbelTransverseDistance_cosh]
  exact le_add_of_nonneg_right (sq_nonneg x)

private theorem measurable_greenAbelTransverseIntegrand (s r : ℝ) :
    Measurable (greenAbelTransverseIntegrand s r) := by
  let U : ℝ → ℝ := fun x => greenAbelTransverseDistance r x
  have hU : Continuous U := continuous_greenAbelTransverseDistance.comp
    (continuous_const.prodMk continuous_id)
  change Measurable (fun x : ℝ => 2 * Real.exp (-(s - 1 / 2) * U x) / Real.sinh (U x))
  exact (by fun_prop : Continuous
    (fun x : ℝ => 2 * Real.exp (-(s - 1 / 2) * U x))).measurable.div
      (Real.continuous_sinh.comp hU).measurable

private theorem norm_greenAbelTransverseIntegrand_mul_sinh (s r x : ℝ)
    (hs : 1 / 2 ≤ s) (hx : 0 < x) :
    ‖greenAbelTransverseIntegrand s r x‖ * Real.sinh (greenAbelTransverseDistance r x) ≤ 2 := by
  let u := greenAbelTransverseDistance r x
  have hu := greenAbelTransverseDistance_pos r x hx
  have huS := Real.sinh_pos_iff.mpr hu
  have hExp : Real.exp (-(s - 1 / 2) * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
  change ‖2 * Real.exp (-(s - 1 / 2) * u) / Real.sinh u‖ * Real.sinh u ≤ 2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ huS.ne']
  linarith

/-- Each positive-radius transformed free-profile integral is absolutely
convergent, so subtraction of the two original integrals is valid. -/
theorem integrableOn_greenAbelTransverseIntegrand (s r : ℝ) (hs : 1 / 2 ≤ s) (hr : 0 < r) :
    IntegrableOn (greenAbelTransverseIntegrand s r) (Ioi 0) := by
  have hSinh := Real.sinh_pos_iff.mpr hr
  let b (x : ℝ) := (2 / Real.sinh r + 2) * (1 + x ^ 2)⁻¹
  have hb : Integrable b := integrable_inv_one_add_sq.const_mul _
  apply hb.integrableOn.mono' (measurable_greenAbelTransverseIntegrand s r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  let F := ‖greenAbelTransverseIntegrand s r x‖
  have hFS := norm_greenAbelTransverseIntegrand_mul_sinh s r x hs hx
  have hNear : F ≤ 2 / Real.sinh r := (le_div_iff₀ hSinh).mpr
    ((mul_le_mul_of_nonneg_left (sinh_le_sinh_greenAbelTransverseDistance r x hr.le hx)
      (norm_nonneg _)).trans hFS)
  have hFar : F * x ^ 2 ≤ 2 := (mul_le_mul_of_nonneg_left
    (sq_le_sinh_greenAbelTransverseDistance r x hx) (norm_nonneg _)).trans hFS
  change F ≤ b x
  unfold b
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + x^2)).mpr
  rw [mul_add,mul_one]
  exact add_le_add hNear hFar

private theorem abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := 1) (s := Iic (0 : ℝ))
    (fun x _ => (Real.hasDerivAt_exp x).differentiableAt) (fun x hx => by
      rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)
    (convex_Iic 0) hb ha
  simpa only [Real.norm_eq_abs,one_mul] using h

/-- The difference has a common integrable rational envelope all the way
to the original zero-distance pole. -/
theorem norm_greenAbelTransverseIntegrand_sub_le (s w r x : ℝ)
    (hs : 1 / 2 ≤ s) (hw : 1 / 2 ≤ w) (hx : 0 < x) :
    ‖greenAbelTransverseIntegrand s r x - greenAbelTransverseIntegrand w r x‖ ≤
      (2 * |s - w| + 4) * (1 + x ^ 2)⁻¹ := by
  let u := greenAbelTransverseDistance r x
  let a := -(s - 1 / 2) * u
  let b := -(w - 1 / 2) * u
  let F := ‖greenAbelTransverseIntegrand s r x - greenAbelTransverseIntegrand w r x‖
  have hu := greenAbelTransverseDistance_pos r x hx
  have hSinh := Real.sinh_pos_iff.mpr hu
  have ha : a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  have hEq : F * Real.sinh u = 2 * |Real.exp a - Real.exp b| := by
    change ‖2 * Real.exp a / Real.sinh u - 2 * Real.exp b / Real.sinh u‖ * Real.sinh u = _
    rw [Real.norm_eq_abs,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hSinh,
      show |(2 : ℝ)| = 2 by norm_num,div_mul_cancel₀ _ hSinh.ne']
  have hLips : |Real.exp a - Real.exp b| ≤ |s - w| * u := by
    have h := abs_exp_sub_exp_le_of_nonpos ha hb
    have he : a - b = -(s - w) * u := by dsimp only [a,b]; ring
    rwa [he,abs_mul,abs_neg,abs_of_pos hu] at h
  have hU : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu.le
  have hNear : F ≤ 2 * |s - w| := by
    apply (mul_le_mul_iff_left₀ hSinh).mp
    rw [hEq]
    calc
      _ ≤ 2 * (|s - w| * u) := mul_le_mul_of_nonneg_left hLips (by norm_num)
      _ ≤ (2 * |s - w|) * Real.sinh u := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hU (by positivity)
  have hFar : F * x ^ 2 ≤ 4 := by
    have hD := abs_sub_le (Real.exp a) 0 (Real.exp b)
    rw [sub_zero,zero_sub,abs_neg,abs_of_pos (Real.exp_pos a),abs_of_pos (Real.exp_pos b)] at hD
    have hExp := add_le_add (Real.exp_le_one_iff.mpr ha) (Real.exp_le_one_iff.mpr hb)
    calc
      _ ≤ F * Real.sinh u := mul_le_mul_of_nonneg_left
        (sq_le_sinh_greenAbelTransverseDistance r x hx) (norm_nonneg _)
      _ = _ := hEq
      _ ≤ 4 := by linarith
  change F ≤ _
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + x^2)).mpr
  rw [mul_add,mul_one]
  exact add_le_add hNear hFar

/-- For the original Green difference, the unique continuous extension at
the physical diagonal agrees with the exact zero-radius transverse integral. -/
theorem original_free_green_relative_diagonal_eq_transverse (s w : ℝ)
    (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (hc : ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
    c = ((((2 * Real.pi * Real.sqrt 2)⁻¹ *
      ∫ x in Ioi (0 : ℝ), greenAbelTransverseIntegrand s 0 x -
        greenAbelTransverseIntegrand w 0 x) : ℝ) : ℂ) := by
  let P (r x : ℝ) := greenAbelTransverseIntegrand s r x - greenAbelTransverseIntegrand w r x
  let b (x : ℝ) := (2 * |s - w| + 4) * (1 + x ^ 2)⁻¹
  have hs' : (1 / 2 : ℝ) ≤ s := by linarith
  have hw' : (1 / 2 : ℝ) ≤ w := by linarith
  have hb : Integrable b := integrable_inv_one_add_sq.const_mul _
  have hInt : Tendsto (fun r : ℝ => ∫ x in Ioi (0 : ℝ), P r x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ), P 0 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ))) b
    · exact Eventually.of_forall fun r =>
        ((measurable_greenAbelTransverseIntegrand s r).sub
          (measurable_greenAbelTransverseIntegrand w r)).aestronglyMeasurable
    · exact Eventually.of_forall fun r => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact norm_greenAbelTransverseIntegrand_sub_le s w r x hs' hw' hx
    · exact hb.integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hCont (k : ℝ) : ContinuousAt (fun r : ℝ => greenAbelTransverseIntegrand k r x) 0 := by
        let U : ℝ → ℝ := fun r => greenAbelTransverseDistance r x
        have hU : Continuous U := continuous_greenAbelTransverseDistance.comp
          (continuous_id.prodMk continuous_const)
        have hS : Real.sinh (U 0) ≠ 0 :=
          (Real.sinh_pos_iff.mpr (greenAbelTransverseDistance_pos 0 x hx)).ne'
        change ContinuousAt (fun r : ℝ => 2 * Real.exp (-(k - 1 / 2) * U r) / Real.sinh (U r)) 0
        exact (by fun_prop : Continuous
          (fun r : ℝ => 2 * Real.exp (-(k - 1 / 2) * U r))).continuousAt.div
            (Real.continuous_sinh.comp hU).continuousAt hS
      exact ((hCont s).sub (hCont w)).tendsto.mono_left nhdsWithin_le_nhds
  let k := (2 * Real.pi * Real.sqrt 2)⁻¹
  have hComplex := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds (x := k) |>.mul hInt)
  let G := Function.update (fun r : ℝ =>
    freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  have hEq : G =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => ((k * ∫ x in Ioi (0 : ℝ), P r x : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    dsimp only [G]
    rw [Function.update_of_ne hr'.ne',free_hyperbolic_green_profile_abel_transverse s r hs hr',
      free_hyperbolic_green_profile_abel_transverse w r hw hr',← Complex.ofReal_sub]
    congr 1
    dsimp only [k,P]
    rw [integral_sub (integrableOn_greenAbelTransverseIntegrand s r hs' hr')
      (integrableOn_greenAbelTransverseIntegrand w r hw' hr'),mul_sub]
  have hLim := (hc 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hc' := tendsto_nhds_unique_of_eventuallyEq hLim hComplex hEq
  simpa only [Function.update_self,k,P] using hc'

end WP.V5.Spectral.SchulzeExact
