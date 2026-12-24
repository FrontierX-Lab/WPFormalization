import Papers.WP.Proof.Spectral.PantsScaleGrowth
import Papers.WP.Proof.Critical.SurvivingMixedVolumeRatios

/-! Two-sided linear bounds for the literal cusp profile and pants scale.
All constants are absolute, and no restriction is imposed on cusp density. -/

noncomputable section
namespace WP.V5.Stage1.ShortPantsScale
open Set Filter
open scoped Topology

lemma J_le_critical (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) : J Y ≤ xCritical := by
  apply ge_of_tendsto Analysis.J_tendsto_critical
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hY.2).filter_mono nhdsWithin_le_nhds] with t ht hYt
  exact Analysis.chain_J_strictMonoOn.monotoneOn hY ⟨hY.1.trans hYt.le,ht⟩ hYt.le

lemma profileC_linear_lower (l : ℝ) (hl : 0 ≤ l) :
    (Real.pi^2/xCritical)*(1+l) ≤ profileC l := by
  have hs := Analysis.densityY_spec l hl
  have hD := Analysis.J_sub_XR_pos_interior _ hs.1
  have hx := XR_nonneg_interior _ hs.1
  have hj := J_le_critical _ hs.1
  have hxcrit : XR (densityY l) ≤ xCritical :=
    (XR_strictMonoOn hs.1.2.le (by simp) hs.1.2).le
  have he := Analysis.density_J_formula_on_domain (densityY l)
    (Analysis.stationaryParameterDomain_contains _ hs.1)
  rw [hs.2] at he
  have hm : l*(J (densityY l)-XR (densityY l)) = 2*XR (densityY l) :=
    (eq_div_iff hD.ne').mp he
  have hid : (1+l)*(J (densityY l)-XR (densityY l)) =
      J (densityY l)+XR (densityY l) := by nlinarith only [hm]
  rw [Analysis.volume_profile_C_physical l hl, Analysis.volumeProfileCPhysical]
  apply (le_div_iff₀ hD).mpr
  rw [mul_assoc, hid, div_mul_eq_mul_div]
  apply (div_le_iff₀ Analysis.xCritical_pos_parameter).mpr
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hj hxcrit) (sq_nonneg Real.pi)]

lemma pantsScale_upper (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pantsScale g n ≤ (xCritical/(8*Real.pi^2))*(n : ℝ)^2/((g : ℝ)+n) := by
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := Analysis.volume_profile_C_pos ((n : ℝ)/g) (by positivity)
  have hb := profileC_linear_lower ((n : ℝ)/g) (by positivity)
  have hden : (8*Real.pi^2/xCritical)*((g : ℝ)+n) ≤
      8*(g : ℝ)*profileC ((n : ℝ)/g) := by
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*(g : ℝ) by positivity)
    convert hh using 1
    field_simp
  have hd : 0 < (8*Real.pi^2/xCritical)*((g : ℝ)+n) := by
    exact mul_pos (div_pos (by positivity) Analysis.xCritical_pos_parameter) (by positivity)
  unfold pantsScale
  calc
    _ ≤ (n : ℝ)^2/(8*g*profileC ((n : ℝ)/g)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ (n : ℝ)^2/((8*Real.pi^2/xCritical)*((g : ℝ)+n)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hd hden
    _ = _ := by field_simp

lemma pantsScale_uniform_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g n : ℕ, 1 ≤ g → 2 ≤ n →
      c*(n : ℝ)^2/((g : ℝ)+n) ≤ pantsScale g n ∧
      pantsScale g n ≤ C*(n : ℝ)^2/((g : ℝ)+n) := by
  refine ⟨1/(64*Real.pi^2),xCritical/(8*Real.pi^2),by positivity,
    div_pos Analysis.xCritical_pos_parameter (by positivity),?_⟩
  intro g n hg hn
  refine ⟨?_,pantsScale_upper g n hg hn⟩
  convert WP.Spectral.pantsScale_lower g n hg hn using 1
  field_simp

end WP.V5.Stage1.ShortPantsScale
