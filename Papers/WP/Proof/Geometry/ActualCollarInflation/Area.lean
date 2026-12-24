import Papers.WP.Proof.Geometry.ActualCollarInflation.Density

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CollarInflation
open Set MeasureTheory
open scoped _root_.Topology ENNReal

lemma exp_abs_le_two_cosh (r:ℝ):Real.exp |r| ≤ 2*Real.cosh r := by
  by_cases hr:0 ≤ r
  · rw [abs_of_nonneg hr,Real.cosh_eq]
    nlinarith [Real.exp_pos (-r)]
  · rw [abs_of_nonpos (le_of_not_ge hr),Real.cosh_eq]
    nlinarith [Real.exp_pos r]

lemma inverse_cosh_le_exp_abs (r:ℝ):1/Real.cosh r ≤ 2*Real.exp (-|r|) := by
  apply (div_le_iff₀ (Real.cosh_pos r)).mpr
  have h:=mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh r) (Real.exp_pos (-|r|)).le
  have he:Real.exp (-|r|)*Real.exp |r|=1:=by rw [←Real.exp_add];simp
  rw [he] at h
  nlinarith only [h]

lemma exp_abs_integrable : Integrable (fun r:ℝ=>Real.exp (-|r|)) := by
  have hp:IntegrableOn (fun r:ℝ=>Real.exp (-|r|)) (Ioi 0):=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun r hr=>by rw [abs_of_pos hr]) measurableSet_Ioi
  have hn:IntegrableOn (fun r:ℝ=>Real.exp (-|r|)) (Iic 0):=
    (integrableOn_exp_Iic 0).congr_fun (fun r hr=>by rw [abs_of_nonpos hr,neg_neg]) measurableSet_Iic
  have hi:=hn.union hp
  simpa only [Iic_union_Ioi,integrableOn_univ] using hi

lemma exp_abs_integral : (∫r:ℝ,Real.exp (-|r|))=2 := by
  calc
    _ = 2*(∫r:ℝ in Ioi 0,Real.exp (-r)):=integral_comp_abs (f:=fun r:ℝ=>Real.exp (-r))
    _ = 2:=by rw [integral_exp_neg_Ioi_zero];norm_num

lemma added_fermi_area_exp_bound (b ell r:ℝ)(hb:0<b)(hell:0<ell):
    addedFermiArea b ell r ≤ (50*b^2/ell)*Real.exp (-|r|) := by
  apply (added_fermi_area_bound b ell r hb hell).trans
  have h:=mul_le_mul_of_nonneg_left (inverse_cosh_le_exp_abs r)
    (show 0 ≤ 25*b^2/ell by positivity)
  convert h using 1 <;> ring

lemma added_fermi_area_continuous (b ell:ℝ)(hell:0<ell):Continuous (addedFermiArea b ell) := by
  exact (((inflated_fermi_smooth b ell).continuous.pow 2).sub
    (continuous_const.mul Real.continuous_cosh |>.pow 2)).div
      (continuous_const.mul Real.continuous_cosh) (fun r=>(old_fermi_density_pos ell r hell).ne')

/-- The explicit inflated original Fermi collar adds at most C/ell area,
with a constant depending ONLY on the fixed b. This is a TRUE integral,
not a volume/expected-area premise. All finite collar widths are included. -/
theorem actual_radial_added_area (b ell:ℝ)(hb:0<b)(hell:0<ell) :
    Integrable (addedFermiArea b ell) ∧
      (∫r:ℝ,addedFermiArea b ell r) ≤ 100*b^2/ell := by
  have hi:=exp_abs_integrable.const_mul (50*b^2/ell)
  have hiA:Integrable (addedFermiArea b ell):=by
    apply hi.mono' (added_fermi_area_continuous b ell hell).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (added_fermi_area_nonneg b ell r hb hell)]
    exact added_fermi_area_exp_bound b ell r hb hell
  refine ⟨hiA,?_⟩
  have h:=integral_mono hiA hi (fun r=>added_fermi_area_exp_bound b ell r hb hell)
  rw [integral_const_mul,exp_abs_integral] at h
  convert h using 1
  ring

end WP.V5.Spectral.CollarInflation
