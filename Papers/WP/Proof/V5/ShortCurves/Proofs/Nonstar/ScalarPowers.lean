import Papers.WP.Proof.RandomGeometry.GeneralPlanarNonstarNumerics
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderFiberSums

/-! The literal nonnegative density power of source PC7. All bounds retain
its saddle power, including zero-density sequences. -/

noncomputable section
namespace WP.V5.Stage1.ShortNonstar
open Set Filter
open scoped Topology BigOperators

def densityPower (N x : ℝ) (r a d : ℕ) : ℝ :=
  N ^ ((d : ℤ)-(r : ℤ)) * x ^ (a-d-r)

lemma densityPower_nonneg (N x : ℝ) (hN : 0 < N) (hx : 0 ≤ x) (r a d : ℕ) :
    0 ≤ densityPower N x r a d :=
  mul_nonneg (zpow_pos hN _).le (pow_nonneg hx _)

lemma densityPower_upper (N x : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) (hxc : x ≤ xCritical)
    (r a d K : ℕ) (hd : d < r) (haK : a ≤ K) :
    densityPower N x r a d ≤ (max 1 xCritical)^K/N := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hn := zpow_le_zpow_right₀ hN (show (d : ℤ)-(r : ℤ) ≤ -1 by omega)
  have hD : 1 ≤ max (1 : ℝ) xCritical := le_max_left _ _
  have hxD : x ≤ max (1 : ℝ) xCritical := hxc.trans (le_max_right _ _)
  have hp := (pow_le_pow_left₀ hx hxD (a-d-r)).trans
    (pow_le_pow_right₀ hD (show a-d-r ≤ K by omega))
  have hm := mul_le_mul hn hp (pow_nonneg hx _) (zpow_pos hNp (-1)).le
  simpa only [densityPower, zpow_neg_one, div_eq_mul_inv, mul_comm] using hm

lemma nonstar_base_factor_bound (N x P V U T : ℝ) (r a d K : ℕ)
    (hN : 0 < N) (hx : 0 < x) (hP : 0 < P) (hV : V ≠ 0)
    (ha : r+d ≤ a) (haK : a ≤ K)
    (hR : (P*N/x)^(a-d)*U/V ≤ 2) :
    N^a*U/V*(T^2/(2*(N*x/(4*P))))^r ≤
      (2*(max 1 P⁻¹)^K*(2*T^2)^r)*densityPower N x r a d := by
  let E := a-d-r
  have he : E ≤ K := by dsimp [E]; omega
  have hM : 1 ≤ max (1 : ℝ) P⁻¹ := le_max_left _ _
  have hweight : (P⁻¹)^E ≤ (max (1 : ℝ) P⁻¹)^K :=
    (pow_le_pow_left₀ (inv_pos.mpr hP).le (le_max_right _ _) E).trans
      (pow_le_pow_right₀ hM he)
  have hpow : N^d/N^r = N^((d : ℤ)-(r : ℤ)) := by
    rw [zpow_sub₀ hN.ne', zpow_natCast, zpow_natCast]
  have hfactor := RandomGeometry.general_planar_nonstar_algebra N x P V U T r a d ha
    hN.ne' hx.ne' hP.ne' hV
  have hB : 0 ≤ densityPower N x r a d := densityPower_nonneg N x hN hx.le r a d
  have hF : 0 ≤ (2*T^2)^r := pow_nonneg (by positivity) _
  calc
    _ = ((P*N/x)^(a-d)*U/V)*
        (densityPower N x r a d*(P⁻¹)^E*(2*T^2)^r) := by
      rw [hfactor, hpow, div_eq_mul_inv, mul_pow]
      dsimp [densityPower, E]
      ring
    _ ≤ 2*(densityPower N x r a d*(P⁻¹)^E*(2*T^2)^r) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ 2*(densityPower N x r a d*(max 1 P⁻¹)^K*(2*T^2)^r) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hB) hF)
        (by norm_num)
    _ = _ := by ring

end WP.V5.Stage1.ShortNonstar
