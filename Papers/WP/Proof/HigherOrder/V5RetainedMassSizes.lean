import Papers.WP.Proof.Volumes.PointMassCompact

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma inverse_universalV_compact_bounds (P : PsiTheory) (b : ℝ) (hb : 0 ≤ b)
    (hbx : b < xCritical) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) b,
      c ≤ 1/(universalV P x).re ∧ 1/(universalV P x).re ≤ C := by
  have hv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) b) : 0 < (universalV P x).re :=
    (PositiveConvolution.universalV_positive_real P x ⟨hx.1,hx.2.trans_lt hbx⟩).1
  have hc : ContinuousOn (fun x : ℝ => 1/(universalV P x).re) (Icc (0 : ℝ) b) := by
    apply continuousOn_const.div
    · intro x hx
      have ha := PositiveConvolution.universalV_analytic_disk P (x : ℂ)
        (by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1] using hx.2.trans_lt hbx)
      exact (Complex.continuous_re.continuousAt.comp
        (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    · intro x hx
      exact (hv x hx).ne'
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hc
  obtain ⟨v,hv',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc
  exact ⟨1/(universalV P u).re, 1/(universalV P v).re,
    one_div_pos.mpr (hv u hu), one_div_pos.mpr (hv v hv'),
    fun x hx => ⟨hmin hx,hmax hx⟩⟩

lemma retained_mass_sizes_proved (P : PsiTheory) :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc a b,
        c ≤ 1/(universalV P x).re ∧ 1/(universalV P x).re ≤ C ∧
        c ≤ x/(universalV P x).re ∧ x/(universalV P x).re ≤ C) ∧
    (∃ ε c C : ℝ, 0 < ε ∧ ε < xCritical ∧ 0 < c ∧ 0 < C ∧
      ∀ x ∈ Ioo (0:ℝ) ε, c ≤ 1/(universalV P x).re ∧
        1/(universalV P x).re ≤ C ∧ c*x ≤ x/(universalV P x).re ∧
        x/(universalV P x).re ≤ C*x) := by
  constructor
  · intro a b ha hab hbx
    obtain ⟨c,C,hc,hC,hbound⟩ := inverse_universalV_compact_bounds P b (ha.le.trans hab) hbx
    refine ⟨min c (a*c),max C (b*C),lt_min hc (mul_pos ha hc),
      lt_of_lt_of_le hC (le_max_left _ _),?_⟩
    intro x hx
    have hx0 : 0 ≤ x := ha.le.trans hx.1
    have hf := hbound x ⟨hx0,hx.2⟩
    refine ⟨(min_le_left _ _).trans hf.1,hf.2.trans (le_max_left _ _),?_,?_⟩
    · calc
        _ ≤ a*c := min_le_right _ _
        _ ≤ x*(1/(universalV P x).re) := mul_le_mul hx.1 hf.1 hc.le hx0
        _ = _ := by ring
    · calc
        _ = x*(1/(universalV P x).re) := by ring
        _ ≤ b*C := mul_le_mul hx.2 hf.2 (le_trans hc.le hf.1) (ha.le.trans hab)
        _ ≤ _ := le_max_right _ _
  · have he : 0 < xCritical/2 := by exact div_pos Analysis.xCritical_pos_parameter (by norm_num)
    have hex : xCritical/2 < xCritical := by linarith [Analysis.xCritical_pos_parameter]
    obtain ⟨c,C,hc,hC,hbound⟩ := inverse_universalV_compact_bounds P (xCritical/2) he.le hex
    refine ⟨xCritical/2,c,C,he,hex,hc,hC,?_⟩
    intro x hx
    have hf := hbound x ⟨hx.1.le,hx.2.le⟩
    refine ⟨hf.1,hf.2,?_,?_⟩
    · simpa only [div_eq_mul_inv, one_mul,mul_comm] using
        mul_le_mul_of_nonneg_left hf.1 hx.1.le
    · simpa only [div_eq_mul_inv, one_mul,mul_comm] using
        mul_le_mul_of_nonneg_left hf.2 hx.1.le

end WP.HigherOrder.V5
