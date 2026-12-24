import Papers.WP.Proof.HigherOrder.V5PureXiDefinitions
import Papers.WP.Proof.HigherOrder.V5LogGammaAffineLeading

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Real

lemma actualPureXi_pos (g : ℕ) (hg : 2 ≤ g) : 0 < actualPureXi g := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hΓ3 := Real.Gamma_pos_of_pos (show 0 < 3*(g : ℝ)-2 by linarith)
  have hΓ2 := Real.Gamma_pos_of_pos (show 0 < 2*(g : ℝ)-1/2 by linarith)
  have hΓ5 := Real.Gamma_pos_of_pos (show 0 < 5*(g : ℝ)-5 by linarith)
  have hS : 0 < External.stokesAmplitude := by
    unfold External.stokesAmplitude
    exact div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have hA : 0 < External.painleveAction := by unfold External.painleveAction; positivity
  have hAp := Real.rpow_pos_of_pos hA (2*(g : ℝ)-1/2)
  have hd1p : 0 < 5*(g : ℝ)-5 := by linarith
  have hd2p : 0 < 5*(g : ℝ)-3 := by linarith
  unfold actualPureXi
  exact div_pos (mul_pos hS (by positivity)) (by positivity)

lemma actualPureXi_log_identity (g : ℕ) (hg : 2 ≤ g) :
    log (actualPureXi g) =
      (log (Gamma (3*(g : ℝ)-2))-WP.Analysis.logGammaMain (3*g)+2*log (3*g)) +
      (log (Gamma (2*(g : ℝ)-1/2))-WP.Analysis.logGammaMain (2*g)+(1/2)*log (2*g)) -
      (log (Gamma (5*(g : ℝ)-5))-WP.Analysis.logGammaMain (5*g)+5*log (5*g)) -
      log (1-1/(g : ℝ))-log (1-3/(5*(g : ℝ))) := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : 0 < (g : ℝ) := by linarith
  have hΓ3 := Real.Gamma_pos_of_pos (show 0 < 3*(g : ℝ)-2 by linarith)
  have hΓ2 := Real.Gamma_pos_of_pos (show 0 < 2*(g : ℝ)-1/2 by linarith)
  have hΓ5 := Real.Gamma_pos_of_pos (show 0 < 5*(g : ℝ)-5 by linarith)
  have hS : 0 < External.stokesAmplitude := by
    unfold External.stokesAmplitude
    exact div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have hA : 0 < External.painleveAction := by unfold External.painleveAction; positivity
  have hAp := Real.rpow_pos_of_pos hA (2*(g : ℝ)-1/2)
  have h3 : ((3*g-3 : ℕ) : ℝ) = 3*(g : ℝ)-3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3*g)]; push_cast; ring
  have h5 : ((5*g-5 : ℕ) : ℝ) = 5*(g : ℝ)-5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ 5*g)]; push_cast; ring
  have hd1 : 5*(g : ℝ)-5 = (5*(g : ℝ))*(1-1/(g : ℝ)) := by field_simp
  have hd2 : 5*(g : ℝ)-3 = (5*(g : ℝ))*(1-3/(5*(g : ℝ))) := by field_simp
  have hu1 : 0 < 1-1/(g : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hgp).mpr (by linarith)
  have hu2 : 0 < 1-3/(5*(g : ℝ)) := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < 5*(g : ℝ))).mpr (by linarith)
  have hlogA : log External.painleveAction = 3*log 2+(1/2)*log 3-log 5 := by
    unfold External.painleveAction
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt (by norm_num)]
    have h8 : log (8 : ℝ) = 3*log 2 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    rw [h8]; ring
  have hlogS : log External.stokesAmplitude = (1/4)*log 3-log 2-(1/2)*log Real.pi := by
    unfold External.stokesAmplitude
    simp only [Real.rpow_eq_pow]
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_sqrt Real.pi_pos.le]
    ring
  have h4 : log (4 : ℝ) = 2*log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h15 : log (15 : ℝ) = log 3+log 5 := by
    rw [show (15 : ℝ) = 3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hmain : log (sqrt (2*Real.pi)) = (1/2)*(log 2+log Real.pi) := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  have hd1p : 0 < 5*(g : ℝ)-5 := by linarith
  have hd2p : 0 < 5*(g : ℝ)-3 := by linarith
  unfold actualPureXi
  simp only [Real.rpow_eq_pow]
  simp (disch := exact ne_of_gt (by positivity)) only [Real.log_div, Real.log_mul, Real.log_pow]
  simp only [Real.log_rpow hA, hlogA, hlogS, h3, h5, Nat.cast_mul,
    Nat.cast_ofNat, h4, h15]
  have hld1 : log (5*(g : ℝ)-5) = log 5+log (g : ℝ)+log (1-1/(g : ℝ)) := by
    rw [hd1, Real.log_mul (by positivity : (5 : ℝ)*(g : ℝ) ≠ 0) hu1.ne',
      Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hgp.ne']
  have hld2 : log (5*(g : ℝ)-3) = log 5+log (g : ℝ)+log (1-3/(5*(g : ℝ))) := by
    rw [hd2, Real.log_mul (by positivity : (5 : ℝ)*(g : ℝ) ≠ 0) hu2.ne',
      Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hgp.ne']
  rw [hld1, hld2]
  unfold WP.Analysis.logGammaMain
  rw [hmain]
  simp (disch := positivity) only [Real.log_mul]
  ring

end WP.HigherOrder.V5
