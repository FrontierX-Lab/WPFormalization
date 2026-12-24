import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.StationaryLaw

/-! The joint law of the peak and continuing angles of an actual full step. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


def peakPair (s : SpineStep) : ℝ × ℝ :=
  (finiteType s + continuationType s, continuationType s)

theorem measurable_peakPair : Measurable peakPair :=
  (measurable_labelPair.snd.add measurable_labelPair.fst).prodMk measurable_labelPair.fst

def peakDensity (x : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * orientedSplitDensity x (-p.2 + p.1) p.2)

theorem measurable_peakDensity (x : ℝ) : Measurable (peakDensity x) := by
  have hm : Measurable (fun p : ℝ × ℝ => (-p.2 + p.1, p.2)) :=
    (measurable_snd.neg.add measurable_fst).prodMk measurable_snd
  unfold peakDensity
  simpa only [Function.comp_def, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    using ((split_density_measurable x).comp hm).const_mul (ENNReal.ofReal 2)

theorem actual_peakPair_map (x : ℝ) :
    (spineStepMeasure x).map peakPair = volume.withDensity (peakDensity x) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => f (p.2+p.1,p.1)
  have hg : Measurable g := hf.comp ((measurable_snd.add measurable_fst).prodMk measurable_fst)
  rw [lintegral_map hf measurable_peakPair,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_peakDensity x) hf]
  change (∫⁻ s, g (labelPair s) ∂spineStepMeasure x) = _
  rw [actual_step_pair_density_lintegral x g hg, Measure.volume_eq_prod]
  have hd : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (2 * orientedSplitDensity x p.2 p.1) * g p) := by
    simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (((split_density_measurable x).comp measurable_swap).const_mul _).mul hg
  rw [← (measurePreserving_prod_neg_add_swap (volume : Measure ℝ) volume).lintegral_comp hd]
  apply lintegral_congr
  intro p
  simp only [peakDensity,Pi.mul_apply,g,
    show -p.2 + p.1 + p.2 = p.1 by ring]

theorem peakDensity_real (x : SpineType) (t y : ℝ) :
    (peakDensity x (t,y)).toReal =
      if t ∈ Ioo (x : ℝ) Real.pi ∧ y ∈ Icc (0 : ℝ) t
      then 2 * (Fcrit (t-y) * H y / H x) else 0 := by
  unfold peakDensity
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (oriented_density_nonneg
    (x : ℝ) y (-y+t) x.property))]
  unfold orientedSplitDensity
  simp only [neg_add_eq_sub,sub_add_cancel,sub_nonneg,mem_Ioo,mem_Icc]
  split_ifs with h h' h'
  · rfl
  · exact False.elim (h' ⟨⟨h.2.2.1,h.2.2.2⟩,h.2.1,h.1⟩)
  · exact False.elim (h ⟨h'.2.2,h'.2.1,h'.1⟩)
  · exact mul_zero _

end WP.V5.Brownian.BC.StationaryLabelPair
