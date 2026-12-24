import Papers.WP.Proof.HigherOrder.V5PureXiLogarithm

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Real

lemma actualPureXi_log_error (g : ℕ) (hg : 8 ≤ g) :
    |log (actualPureXi g)| ≤ 200/(g : ℝ) := by
  have hgR : (8 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : 0 < (g : ℝ) := by linarith
  have e3 := WP.Analysis.V5.logGamma_affine_leading_error (3*(g : ℝ)) (-2)
    (by norm_num; linarith : 2*|-2|+4 ≤ 3*(g : ℝ))
  have e2 := WP.Analysis.V5.logGamma_affine_leading_error (2*(g : ℝ)) (-(1/2))
    (by norm_num; linarith : 2*|-(1/2)|+4 ≤ 2*(g : ℝ))
  have e5 := WP.Analysis.V5.logGamma_affine_leading_error (5*(g : ℝ)) (-5)
    (by norm_num; linarith : 2*|-5|+4 ≤ 5*(g : ℝ))
  norm_num at e3 e2 e5
  have sub_bound (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have u1 := WP.Analysis.V5.abs_log_one_sub_le_twice (1/(g : ℝ)) (by positivity)
    ((div_le_iff₀ hgp).mpr (by linarith))
  have u2 := WP.Analysis.V5.abs_log_one_sub_le_twice (3/(5*(g : ℝ))) (by positivity)
    ((div_le_iff₀ (by positivity : 0 < 5*(g : ℝ))).mpr (by linarith))
  rw [actualPureXi_log_identity g (by omega)]
  have he := sub_bound
    (((log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g)) +
      (log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g)) -
      (log (Gamma (5*(g : ℝ)-5))-WP.Analysis.logGammaMain (5*g)+5*log (5*g))) -
      log (1-1/(g : ℝ))) (log (1-3/(5*(g : ℝ))))
  apply he.trans
  have hs := sub_bound
    ((log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g)) +
      (log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g)) -
      (log (Gamma (5*(g : ℝ)-5))-WP.Analysis.logGammaMain (5*g)+5*log (5*g)))
      (log (1-1/(g : ℝ)))
  have ht := sub_bound
    ((log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g)) +
      (log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g)))
      (log (Gamma (5*(g : ℝ)-5))-WP.Analysis.logGammaMain (5*g)+5*log (5*g))
  have ha := abs_add_le
    (log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g))
    (log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g))
  have e3' : |log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g)| ≤ 34/(3*(g : ℝ)) := by
    convert e3 using 1
  have e2' : |log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g)| ≤ (41/2)/(2*(g : ℝ)) := by
    convert e2 using 1
  have e5' : |log (Gamma (5*(g : ℝ)-5))-WP.Analysis.logGammaMain (5*g)+5*log (5*g)| ≤ 88/(5*(g : ℝ)) := by
    convert e5 using 1
  have hc : 34/(3*(g : ℝ))+(41/2)/(2*(g : ℝ))+88/(5*(g : ℝ))+
      2*(1/(g : ℝ))+2*(3/(5*(g : ℝ))) ≤ 200/(g : ℝ) := by
    field_simp
    norm_num
  linarith

lemma actualPureXi_leading_error (g : ℕ) (hg : 200 ≤ g) :
    |actualPureXi g-1| ≤ 400/(g : ℝ) := by
  have hgR : (200 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : 0 < (g : ℝ) := by linarith
  have e := actualPureXi_log_error g (by omega)
  have he : |log (actualPureXi g)| ≤ 1 := e.trans ((div_le_one hgp).mpr hgR)
  have hx := Real.abs_exp_sub_one_le he
  rw [Real.exp_log (actualPureXi_pos g (by omega))] at hx
  calc
    _ ≤ 2*|log (actualPureXi g)| := hx
    _ ≤ 2*(200/(g : ℝ)) := mul_le_mul_of_nonneg_left e (by norm_num)
    _ = _ := by ring

end WP.HigherOrder.V5
