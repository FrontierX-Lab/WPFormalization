import Mathlib

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CuspEndpoint
open Filter
open scoped Topology

lemma cusp_count_tendsto (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => (ns j : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ hd
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with j hj
  have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hj
  exact div_le_self (by positivity) hgr

lemma modified_density_tendsto (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => 2 * ((ns j : ℝ) - 1) / (2 * (gs j : ℝ) - 1)) atTop atTop := by
  have hn := cusp_count_tendsto gs ns hg hd
  apply tendsto_atTop_mono' atTop ?_ (hd.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [hg.eventually (eventually_ge_atTop 1), hn.eventually (eventually_ge_atTop 2)] with j hj hnj
  have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hj
  have hgp : (0 : ℝ) < gs j := by linarith
  have hden : (0 : ℝ) < 2 * (gs j : ℝ) - 1 := by linarith
  simp only [← mul_div_assoc]
  rw [div_le_div_iff₀ hgp hden]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ (gs j : ℝ) by positivity)
    (show (0 : ℝ) ≤ (ns j : ℝ) - 2 by linarith)]

lemma genus_correction_tendsto (gs : ℕ → ℕ) (hg : Tendsto gs atTop atTop) :
    Tendsto (fun j => (2 * (gs j : ℝ) - 1) / (2 * (gs j : ℝ))) atTop (𝓝 1) := by
  have hgr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  have hzero := (hgr.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hzero
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with j hj
  have hgr : (0 : ℝ) < gs j := by exact_mod_cast (show 0 < gs j by omega)
  change 1 - (2 * (gs j : ℝ))⁻¹ = _
  field_simp [hgr.ne']

lemma cusp_correction_tendsto (ns : ℕ → ℕ)
    (hn : Tendsto (fun j => (ns j : ℝ)) atTop atTop) :
    Tendsto (fun j => (ns j : ℝ) / ((ns j : ℝ) - 1)) atTop (𝓝 1) := by
  have hshift : Tendsto (fun j => (ns j : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
    linarith
  have hzero := hshift.inv_tendsto_atTop
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hzero
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop (1 : ℝ))] with j hj
  change 1 + ((ns j : ℝ) - 1)⁻¹ = _
  field_simp [(sub_pos.mpr hj).ne']
  ring

end WP.V5.Stage1.CuspEndpoint
