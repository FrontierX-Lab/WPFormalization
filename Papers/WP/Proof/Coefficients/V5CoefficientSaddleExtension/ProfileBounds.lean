import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ProfileFormula

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Analysis
open scoped Topology

lemma extension_logQ_hasDerivAt (χ : ℝ→ℝ) (α : ℝ)
    (hd : DifferentiableAt ℝ χ ((3-α)/2)) (hα : 0<α)
    (hχ : 0<χ ((3-α)/2)) :
    HasDerivAt (fun a : ℝ => -Real.log (4*a*χ ((3-a)/2)))
      (-1/α+deriv χ ((3-α)/2)/(2*χ ((3-α)/2))) α := by
  have hc : HasDerivAt (fun a : ℝ => χ ((3-a)/2))
      (deriv χ ((3-α)/2)*(-1/2)) α := by
    simpa only [Function.comp_def,Pi.sub_apply,id_eq,zero_sub] using
      hd.hasDerivAt.comp α (((hasDerivAt_const α (3:ℝ)).sub (hasDerivAt_id α)).div_const 2)
  have hm : HasDerivAt (fun a : ℝ => 4*a*χ ((3-a)/2))
      (4*χ ((3-α)/2)+4*α*(deriv χ ((3-α)/2)*(-1/2))) α := by
    convert ((hasDerivAt_id α).const_mul 4).mul hc using 1
    · rfl
    · simp only [id_eq,mul_one]
  have hlog := (hm.log (mul_pos (mul_pos (by norm_num) hα) hχ).ne').neg
  convert hlog using 1
  field_simp
  ring

theorem degree_profile_regularized_bounds_proof :
    adjacentProfileQ 3=12/5 ∧ logDegreeProfile 3=0 ∧
    ∃ C : ℝ,0<C ∧ ∀ α∈Ioc (0:ℝ) 3,
      HasDerivWithinAt logDegreeProfile (-Real.log (adjacentProfileQ α)) (Icc (0:ℝ) 3) α ∧
      |derivWithin (fun u => -Real.log (adjacentProfileQ u)) (Icc (0:ℝ) 3) α|≤C*(1+1/α) := by
  obtain ⟨U,hU,hcover,ζ,χ,hζ,hχ,hpos,hζ0,hχ0,hmatch,_⟩ := regularized_saddle_analytic_extensions_proof
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (deriv χ) (Icc (0:ℝ) (3/2)) from
      fun u hu => ((hχ u (hcover hu)).deriv.continuousAt).continuousWithinAt)
  let E : ℝ := max 1 D
  have hE : 0<E := zero_lt_one.trans_le (le_max_left _ _)
  have hderiv (u : ℝ) (hu : u∈Icc (0:ℝ) (3/2)) : |deriv χ u|≤E :=
    (hD u hu).trans (le_max_right 1 D)
  refine ⟨adjacentProfileQ_three,log_profile_three,5*E+1,by positivity,?_⟩
  intro α hα
  have hu : (3-α)/2∈Icc (0:ℝ) (3/2) := by constructor <;>linarith [hα.1,hα.2]
  have hlow : 1/5≤χ ((3-α)/2) := by rw [(hmatch _ hu).2];exact saddleChi_lower _ hu
  have hχp : 0<χ ((3-α)/2) := lt_of_lt_of_le (by norm_num) hlow
  have hQeq (a : ℝ) (ha : a∈Icc (0:ℝ) 3) :
      -Real.log (adjacentProfileQ a)=-Real.log (4*a*χ ((3-a)/2)) := by
    have hv : (3-a)/2∈Icc (0:ℝ) (3/2) := by constructor <;>linarith [ha.1,ha.2]
    rw [(hmatch _ hv).2]
    rfl
  have hd := (extension_logQ_hasDerivAt χ α (hχ _ (hcover hu)).differentiableAt hα.1 hχp).hasDerivWithinAt (s := Icc (0:ℝ) 3)
  have hdq : HasDerivWithinAt (fun u => -Real.log (adjacentProfileQ u))
      (-1/α+deriv χ ((3-α)/2)/(2*χ ((3-α)/2))) (Icc (0:ℝ) 3) α :=
    hd.congr hQeq (hQeq α ⟨hα.1.le,hα.2⟩)
  refine ⟨?_,?_⟩
  · by_cases he : α=3
    · subst α
      exact log_profile_derivative_at_top ζ χ (hζ _ (hcover (by norm_num)))
        (hχ _ (hcover (by norm_num))) hζ0 hχ0 hmatch
    · exact (logDegreeProfile_hasDerivAt α ⟨hα.1,lt_of_le_of_ne hα.2 he⟩).hasDerivWithinAt
  · rw [hdq.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0:ℝ)<3)) α ⟨hα.1.le,hα.2⟩)]
    have hb : |deriv χ ((3-α)/2)/(2*χ ((3-α)/2))|≤5*E/2 := by
      rw [abs_div,abs_of_pos (by positivity : 0<2*χ ((3-α)/2))]
      apply (div_le_iff₀ (by positivity : 0<2*χ ((3-α)/2))).mpr
      have hm := mul_le_mul_of_nonneg_left hlow (show 0≤5*E by positivity)
      nlinarith [hderiv _ hu]
    calc
      _≤|-1/α|+|deriv χ ((3-α)/2)/(2*χ ((3-α)/2))| := abs_add_le _ _
      _≤1/α+5*E/2 := by rw [abs_div,abs_neg,abs_one,abs_of_pos hα.1];exact add_le_add_right hb _
      _≤(5*E+1)*(1+1/α) := by have := one_div_pos.mpr hα.1;nlinarith

end WP.V5.CoefficientsVolume.SaddleExtension
