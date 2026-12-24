import Papers.WP.Proof.Coefficients.V5StableParentProfile.GammaRatio
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.PositiveGenus
open Set WP.TightSeparating

lemma gamma_ratio_geometric (k b : ℕ) (hb : 1 ≤ b) (hkb : k+1 ≤ b) :
    Real.Gamma ((k:ℝ)+1)*Real.Gamma (b:ℝ)/Real.Gamma ((k:ℝ)+(b:ℝ)+1) ≤
      (1/2:ℝ)^k/(b:ℝ) := by
  induction k with
  | zero =>
    have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    simp only [Nat.cast_zero,zero_add,pow_zero,Real.Gamma_one,one_mul]
    rw [Real.Gamma_add_one hbR.ne']
    field_simp
    exact le_rfl
  | succ k ih =>
    have hi := ih (by omega)
    have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
    have hk : 0<(k:ℝ)+1 := by positivity
    have hD : 0<(k:ℝ)+(b:ℝ)+1 := by positivity
    have hnum : Real.Gamma (((k+1:ℕ):ℝ)+1)=((k:ℝ)+1)*Real.Gamma ((k:ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using Real.Gamma_add_one hk.ne'
    have hden : Real.Gamma (((k+1:ℕ):ℝ)+(b:ℝ)+1)=
        ((k:ℝ)+(b:ℝ)+1)*Real.Gamma ((k:ℝ)+(b:ℝ)+1) := by
      convert Real.Gamma_add_one hD.ne' using 1 <;> push_cast <;> ring
    rw [hnum,hden]
    have hf : ((k:ℝ)+1)/((k:ℝ)+(b:ℝ)+1) ≤ 1/2 := by
      apply (div_le_iff₀ hD).mpr
      have hkbR : (k:ℝ)+1 ≤ b := by exact_mod_cast (show k+1≤b by omega)
      linarith
    calc
      _ = (((k:ℝ)+1)/((k:ℝ)+(b:ℝ)+1))*
          (Real.Gamma ((k:ℝ)+1)*Real.Gamma (b:ℝ)/Real.Gamma ((k:ℝ)+(b:ℝ)+1)) := by
        field_simp
        <;> ring
      _ ≤ (1/2)*((1/2:ℝ)^k/(b:ℝ)) := mul_le_mul hf hi
        (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hk).le (Real.Gamma_pos_of_pos hbR).le)
          (Real.Gamma_pos_of_pos hD).le) (by norm_num)
      _ = _ := by rw [pow_succ];ring

lemma gamma_pair_decay (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.Gamma (a:ℝ)*Real.Gamma (b:ℝ)/Real.Gamma ((a:ℝ)+(b:ℝ)) ≤
      (1/2:ℝ)^(a-1)/(b:ℝ) := by
  have h := gamma_ratio_geometric (a-1) b (by omega) (by omega)
  have he : (a-1:ℕ)+1=a := by omega
  have hr : ((a-1:ℕ):ℝ)+1=(a:ℝ) := by exact_mod_cast he
  simpa only [hr,show ((a-1:ℕ):ℝ)+(b:ℝ)+1=(a:ℝ)+(b:ℝ) by linarith] using h

lemma gamma_weight_pair_decay (g a b : ℕ) (hg : 2 ≤ g) (ha : 1 ≤ a)
    (hab : a ≤ b) (he : a+b=2*g-2) :
    gammaWeight a*gammaWeight b/gammaWeight (2*g-1) ≤
      8*Real.exp (-Real.log 2*(a:ℝ))/((g:ℝ)^2*Real.sqrt (a:ℝ)) := by
  have haR : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hgR : (2:ℝ)≤g := by exact_mod_cast hg
  have heR : (a:ℝ)+(b:ℝ)=2*(g:ℝ)-2 := by
    have h : ((a+b:ℕ):ℝ)=(2*g-2:ℕ) := by exact_mod_cast he
    simpa only [Nat.cast_add,Nat.cast_sub (by omega : 2≤2*g),Nat.cast_mul,Nat.cast_ofNat] using h
  have hpar : ((2*g-1:ℕ):ℝ)=(a:ℝ)+(b:ℝ)+1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
    linarith
  have hHb : (a:ℝ)+(b:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show a+b≤2*b by omega)
  have hb1 : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
  have hs : Real.sqrt ((a:ℝ)+(b:ℝ)+1) ≤ 2*Real.sqrt (b:ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ)≤(a:ℝ)+(b:ℝ)+1),
      Real.sq_sqrt hbR.le,Real.sqrt_nonneg ((a:ℝ)+(b:ℝ)+1),Real.sqrt_nonneg (b:ℝ)]
  have hG := gamma_pair_decay a b ha hab
  have hΓ := Real.Gamma_pos_of_pos (show 0<(a:ℝ)+(b:ℝ) by positivity)
  have hp : Real.Gamma ((a:ℝ)+(b:ℝ)+1)=
      ((a:ℝ)+(b:ℝ))*Real.Gamma ((a:ℝ)+(b:ℝ)) := Real.Gamma_add_one (by positivity)
  have hplain : Real.Gamma (a:ℝ)*Real.Gamma (b:ℝ)/
      Real.Gamma ((a:ℝ)+(b:ℝ)+1) ≤ (1/2:ℝ)^(a-1)/((b:ℝ)*((a:ℝ)+(b:ℝ))) := by
    rw [hp,←div_div]
    have h := div_le_div_of_nonneg_right hG (show 0≤(a:ℝ)+(b:ℝ) by positivity)
    convert h using 1 <;> field_simp <;> ring
  have hga : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos.mpr haR
  have hgb : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr hbR
  have hGp : 0<Real.Gamma ((a:ℝ)+(b:ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0<(g:ℝ)^2 := sq_pos_of_pos (by linarith)
  have hexp : Real.exp (-Real.log 2*(a:ℝ))=(1/2:ℝ)^a := by
    rw [show -Real.log 2*(a:ℝ)=(a:ℝ)*(-Real.log 2) by ring,Real.exp_nat_mul,
      Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [hexp,gammaWeight,gammaWeight,gammaWeight,hpar]
  calc
    _ = (Real.Gamma (a:ℝ)*Real.Gamma (b:ℝ)/Real.Gamma ((a:ℝ)+(b:ℝ)+1))*
        (Real.sqrt ((a:ℝ)+(b:ℝ)+1)/(Real.sqrt (a:ℝ)*Real.sqrt (b:ℝ))) := by field_simp
    _ ≤ ((1/2:ℝ)^(a-1)/((b:ℝ)*((a:ℝ)+(b:ℝ))))*(2/Real.sqrt (a:ℝ)) := by
      apply mul_le_mul hplain
      · apply (div_le_div_iff₀ (mul_pos hga hgb) hga).mpr
        nlinarith [mul_le_mul_of_nonneg_left hs hga.le]
      · positivity
      · positivity
    _ ≤ _ := by
      have hden : (g:ℝ)^2 ≤ 2*((b:ℝ)*((a:ℝ)+(b:ℝ))) := by nlinarith
      have hpowa : (1/2:ℝ)^(a-1)=2*(1/2:ℝ)^a := by
        have h:=pow_succ (1/2:ℝ) (a-1)
        rw [Nat.sub_add_cancel ha] at h
        linarith
      rw [hpowa]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by positivity : 0<((b:ℝ)*((a:ℝ)+(b:ℝ)))*Real.sqrt (a:ℝ))
        (mul_pos hg2 hga)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 4*(1/2:ℝ)^a*Real.sqrt (a:ℝ) by positivity)]

end WP.V5.DenseGeometry.PositiveGenus
