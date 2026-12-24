import Papers.WP.Proof.Coefficients.AdjacentChiPrediction

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_codimension_calibration (g k : ℕ) (hg : 1≤g) (hk : k<3*g-2) :
    (2*(k:ℝ)+3)*(3*g-2-k:ℕ)/((trigSaddle g k)^2/2)=
      (2*(k:ℝ)+3)*(complexity g 1:ℝ)*
        saddleChi (((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ)) := by
  have hu := adjacent_mean_parameter_mem g k hg hk.le
  have hh : 0<(complexity g 1:ℝ) := by
    rw [adjacent_complexity_one_cast g hg]
    have : (1:ℝ)≤g := by exact_mod_cast hg
    linarith
  have hm : 0<((3*g-2-k:ℕ):ℝ) := by exact_mod_cast (show 0<3*g-2-k by omega)
  have hz := saddleZeta_pos _ (div_pos hm hh) hu.2
  have he := saddleChi_mul_saddleZeta _ hu
  have heM := (eq_div_iff hh.ne').mp he
  rw [trigSaddle_square_saddleZeta g k hg hk]
  field_simp
  nlinarith only [congrArg (fun x:ℝ => (2*(k:ℝ)+3)*x) heM]

lemma exp_relative_error_of_bounded_log (D r : ℝ) (hD : 0≤D) (hr : 0<r)
    (hlog : |Real.log r|≤D) : |r-1|≤Real.exp D*|Real.log r| := by
  have hl : Real.log r∈Icc (-D) D := abs_le.mp hlog
  have hh := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=Real.exp D) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)];exact Real.exp_le_exp.mpr hx.2)
    (show (0:ℝ)∈Icc (-D) D by constructor <;>linarith) hl
  simpa only [Real.norm_eq_abs,Real.exp_log hr,Real.exp_zero,sub_zero] using hh

theorem exact_codimension_prediction_calibration_proof :
    ∃ C : ℝ,0<C ∧ ∀ g k : ℕ,1≤g → 1≤k → k<3*g-2 →
      (2*(k:ℝ)+3)*(3*g-2-k:ℕ)/((trigSaddle g k)^2/2)=
        (2*(k:ℝ)+3)*(complexity g 1:ℝ)*
          saddleChi (((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ)) ∧
      |adjacentSaddlePrediction g k/((g:ℝ)^2*adjacentProfileQ ((k:ℝ)/g))-1|≤
        C*(1/(k:ℝ)+1/(g:ℝ)) := by
  obtain ⟨D,hD,hcal⟩ := adjacentSaddlePrediction_log_calibration
  refine ⟨Real.exp D*D,by positivity,?_⟩
  intro g k hg hk hkN
  refine ⟨actual_codimension_calibration g k hg hkN,?_⟩
  have hgR : (1:ℝ)≤g := by exact_mod_cast hg
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hgp : (0:ℝ)<g := zero_lt_one.trans_le hgR
  have hkp : (0:ℝ)<k := zero_lt_one.trans_le hkR
  have hk3g : (k:ℝ)<3*(g:ℝ) := by exact_mod_cast (show k<3*g by omega)
  have hα : (k:ℝ)/g∈Ioc (0:ℝ) 3 := ⟨div_pos hkp hgp,(div_le_iff₀ hgp).mpr hk3g.le⟩
  have hQ := adjacentProfileQ_pos _ hα
  have hp := adjacentSaddlePrediction_pos g k hg hkN
  let r : ℝ := adjacentSaddlePrediction g k/((g:ℝ)^2*adjacentProfileQ ((k:ℝ)/g))
  have hr : 0<r := div_pos hp (mul_pos (sq_pos_of_pos hgp) hQ)
  have hEq : Real.log r=Real.log (adjacentSaddlePrediction g k/(g:ℝ)^2)-Real.log (adjacentProfileQ ((k:ℝ)/g)) := by
    dsimp [r]
    rw [div_mul_eq_div_div,Real.log_div (div_pos hp (sq_pos_of_pos hgp)).ne' hQ.ne']
  have hl : |Real.log r|≤D/k := by rw [hEq];exact hcal g k hg hk hkN
  have hDD : D/(k:ℝ)≤D := div_le_self hD.le hkR
  have he := exp_relative_error_of_bounded_log D r hD.le hr (hl.trans hDD)
  change |r-1|≤_
  calc
    _≤Real.exp D*|Real.log r| := he
    _≤Real.exp D*(D/(k:ℝ)) := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    _=(Real.exp D*D)*(1/(k:ℝ)) := by ring
    _≤(Real.exp D*D)*(1/(k:ℝ)+1/(g:ℝ)) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : (0:ℝ)≤1/(g:ℝ))) (by positivity)

end WP.V5.CoefficientsVolume.SaddleExtension
