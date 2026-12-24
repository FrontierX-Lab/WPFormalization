import Papers.WP.Proof.Geometry.ActualCollarGeometry.ProfileDerivatives

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation Set

/-- The exact curvature polynomial of F=b*H(f/b), in x=f/b and
tau=f'/f. Its coefficients are the ORIGINAL actual profile derivatives. -/
def profileCurvature (x tau:ℝ):ℝ:=
  -(x^3*(1+tau^2)*deriv profile x/(profile x)^3)
    -x^4*tau^2*deriv (deriv profile) x/(profile x)^3
    +x^4*tau^2*(deriv profile x)^2/(profile x)^4

lemma profileCurvature_continuous:
    Continuous (fun p:ℝ×ℝ=>profileCurvature p.1 p.2):=by
  have hH:Continuous (fun p:ℝ×ℝ=>profile p.1):=profile_smooth.continuous.comp continuous_fst
  have hD:Continuous (fun p:ℝ×ℝ=>deriv profile p.1):=profile_deriv_smooth.continuous.comp continuous_fst
  have hD2:Continuous (fun p:ℝ×ℝ=>deriv (deriv profile) p.1):=
    profile_second_deriv_smooth.continuous.comp continuous_fst
  have h3:∀p:ℝ×ℝ,(profile p.1)^3≠0:=fun p=>pow_ne_zero _ (profile_positive _).ne'
  have h4:∀p:ℝ×ℝ,(profile p.1)^4≠0:=fun p=>pow_ne_zero _ (profile_positive _).ne'
  have h1:=(((continuous_fst.pow 3).mul ((continuous_const (y:=(1:ℝ))).add (continuous_snd.pow 2))).mul hD).div
    (hH.pow 3) h3
  have h2:=(((continuous_fst.pow 4).mul (continuous_snd.pow 2)).mul hD2).div (hH.pow 3) h3
  have hterm3:=(((continuous_fst.pow 4).mul (continuous_snd.pow 2)).mul (hD.pow 2)).div (hH.pow 4) h4
  exact (h1.neg.sub h2).add hterm3

lemma profileCurvature_flat {x:ℝ} (hx:x≤1) (tau:ℝ):profileCurvature x tau=0:=by
  simp only [profileCurvature,profile_deriv_zero hx,profile_second_deriv_zero_left hx,
    mul_zero,zero_div,neg_zero,sub_self,zero_pow two_ne_zero,zero_add]

lemma profileCurvature_old {x:ℝ} (hx:3≤x) (tau:ℝ):profileCurvature x tau= -1:=by
  have hx0:x≠0:=by linarith
  rw [profileCurvature,profile_eq_self x hx,profile_deriv_one hx,profile_second_deriv_zero_right hx]
  field_simp
  ring

/-- ONE constant for the entire explicit interpolation, not a new
curvature-boundedness assumption. The transition part is fixed compact. -/
theorem profileCurvature_uniform:
    ∃K:ℝ,0<K ∧ ∀x tau:ℝ,0<x→tau∈Icc (-1:ℝ) 1→|profileCurvature x tau|≤K:=by
  let S:=Icc (1:ℝ) 3 ×ˢ Icc (-1:ℝ) 1
  have hS:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩:=hS.exists_bound_of_continuousOn profileCurvature_continuous.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro x tau _hx htau
  by_cases hlow:x≤1
  · rw [profileCurvature_flat hlow,abs_zero]
    positivity
  by_cases hhigh:3≤x
  · rw [profileCurvature_old hhigh,abs_neg,abs_one]
    linarith [abs_nonneg C]
  have hp:(x,tau)∈S:=⟨⟨(lt_of_not_ge hlow).le,(lt_of_not_ge hhigh).le⟩,htau⟩
  have hh:=hC (x,tau) hp
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans ((le_abs_self C).trans (by linarith))

end WP.V5.Spectral.CollarGeometry
