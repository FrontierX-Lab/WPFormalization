import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelLocalEquation
import Mathlib.Analysis.Convex.PathConnected

/-! Open star-shaped patches used by the actual local Volterra equation. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric
open WP.External.PainleveAnalytic

lemma exists_convex_path_patch {U : Set ℂ} (hU : IsOpen U)
    {a p : ℂ} (hs : segment ℝ a p ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ a ∈ V ∧ p ∈ V ∧ V ⊆ U := by
  have hc : IsCompact (segment ℝ a p) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hU hs
  refine ⟨interior (cthickening δ (segment ℝ a p)), isOpen_interior,
    ((convex_segment a p).cthickening δ).interior, ?_, ?_, interior_subset.trans hsub⟩
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (left_mem_segment ℝ _ _))
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (right_mem_segment ℝ _ _))

lemma segmentConvolution_analyticOnNhd_of_open_starConvex {U : Set ℂ}
    (hU : IsOpen U) (hstar : StarConvex ℝ (0 : ℂ) U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (segmentConvolution f g) U := by
  intro p hp
  obtain ⟨V, hV, hcv, h0, hpV, hsub⟩ := exists_convex_path_patch hU (hstar.segment_subset hp)
  exact segmentConvolution_analyticOnNhd_of_open_convex hV hcv h0
    (hf.mono hsub) (hg.mono hsub) p hpV

lemma borelSlit_starConvex_real {x : ℝ} (hx : |x| < 1) :
    StarConvex ℝ (x : ℂ) borelSlit := by
  intro y hy a b ha hb hab
  by_cases hb0 : b = 0
  · subst b
    have ha1 : a = 1 := by linarith
    subst a
    right
    simpa only [one_smul, zero_smul, add_zero, Complex.ofReal_re] using hx
  rcases hy with hy | hy
  · left
    simpa only [Complex.add_im, Complex.smul_im, Complex.ofReal_im,
      smul_eq_mul, mul_zero, zero_add] using mul_ne_zero hb0 hy
  · right
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
    calc
      |a * x + b * y.re| ≤ |a * x| + |b * y.re| := abs_add_le _ _
      _ = a * |x| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a + b := by
        have h1 : a * |x| ≤ a := mul_le_of_le_one_right ha hx.le
        have h2 : b * |y.re| < b := mul_lt_of_lt_one_right (lt_of_le_of_ne hb (Ne.symm hb0)) hy
        linarith
      _ = 1 := hab

lemma borelSlit_starConvex_zero : StarConvex ℝ (0 : ℂ) borelSlit := by
  simpa only [Complex.ofReal_zero] using borelSlit_starConvex_real (x := 0) (by norm_num)

/-- Simultaneous genuine domain for H(z) and H(1/2+z). -/
def nativeBorelShiftDomain : Set ℂ := borelSlit ∩ (fun z : ℂ => (1 / 2 : ℂ) + z) ⁻¹' borelSlit

lemma nativeBorelShiftDomain_open : IsOpen nativeBorelShiftDomain :=
  borelSlit_open.inter (borelSlit_open.preimage (by fun_prop))

lemma nativeBorelShiftDomain_starConvex : StarConvex ℝ (0 : ℂ) nativeBorelShiftDomain := by
  apply borelSlit_starConvex_zero.inter
  have h := borelSlit_starConvex_real (x := 1 / 2) (by norm_num)
  have h' : StarConvex ℝ ((0 : ℂ) + 1 / 2) borelSlit := by simpa using h
  simpa only [add_comm] using h'.preimage_add_left

lemma nativeBorelLocalDomain_preconnected :
    IsPreconnected (ball (1 : ℂ) (1 / 4) ∩ borelSlit) := by
  have hcenter : (7 / 8 : ℂ) ∈ ball (1 : ℂ) (1 / 4) := by
    norm_num [mem_ball, dist_eq_norm, show (7 / 8 : ℂ) - 1 = -1 / 8 by norm_num, norm_div]
  have hs : StarConvex ℝ (7 / 8 : ℂ) (ball (1 : ℂ) (1 / 4) ∩ borelSlit) :=
    ((convex_ball _ _).starConvex hcenter).inter
      (by simpa using borelSlit_starConvex_real (x := 7 / 8) (by norm_num))
  exact (hs.isPathConnected ⟨hcenter, Or.inr (by norm_num)⟩).isConnected.isPreconnected

end WP.Analysis.PainleveBorel
