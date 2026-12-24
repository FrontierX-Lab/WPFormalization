import Papers.WP.Proof.Coefficients.BracketSmallDegreeRate

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped Topology

lemma squared_gap_intermediate_bound (D x k L η : ℝ) (hD : 0<D) (hx : 0<x)
    (hk : 1≤k) (hL : 0≤L)
    (hgap : η^2*(k+1)≤D*L^2+D*(k+1)^2/x) :
    η≤(2*Real.sqrt D)*(L/Real.sqrt k+Real.sqrt (k/x)+1/k) := by
  have hkp : 0<k := zero_lt_one.trans_le hk
  have hs : 0<Real.sqrt k := Real.sqrt_pos.mpr hkp
  have hDs := Real.sqrt_nonneg D
  have hDsq := Real.sq_sqrt hD.le
  have hksq := Real.sq_sqrt hkp.le
  have hrat : 0≤k/x := div_nonneg hkp.le hx.le
  have hrsq := Real.sq_sqrt hrat
  have hpoly : (k+1)^2≤4*k^2 := by nlinarith
  have hcore : η^2*k≤D*L^2+4*D*k^2/x := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hD.le) hx.le
    have hh' : D*(k+1)^2/x≤4*D*k^2/x := by
      convert hh using 1
      ring
    calc
      _≤η^2*(k+1) := mul_le_mul_of_nonneg_left (by linarith : k≤k+1) (sq_nonneg η)
      _≤D*L^2+D*(k+1)^2/x := hgap
      _≤_ := add_le_add le_rfl hh' 
  have hsq : η^2≤D*L^2/k+4*D*k/x := by
    have ht : η^2≤(D*L^2+4*D*k^2/x)/k := (le_div_iff₀ hkp).mpr hcore
    convert ht using 1
    field_simp
  let a : ℝ := Real.sqrt D*(L/Real.sqrt k)
  let b : ℝ := 2*Real.sqrt D*Real.sqrt (k/x)
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hasq : a^2=D*L^2/k := by dsimp [a];rw [mul_pow,div_pow,hDsq,hksq];ring
  have hbsq : b^2=4*D*k/x := by dsimp [b];rw [mul_pow,mul_pow,hDsq,hrsq];ring
  have hηab : η≤a+b := by nlinarith only [hsq,hasq,hbsq,ha,hb,mul_nonneg ha hb]
  apply hηab.trans
  dsimp [a,b]
  have hfirst : 0≤L/Real.sqrt k := div_nonneg hL hs.le
  have hlast : 0≤1/k := div_nonneg (by norm_num) hkp.le
  nlinarith only [mul_nonneg hDs hfirst,mul_nonneg hDs hlast]

end WP.V5.CoefficientsVolume.BottomTilt
