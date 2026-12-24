import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.StationaryLaw

/-! The paper's strict triangle convention, bounded/positive actual density,
and the literal logarithmic increment under the a<->pi-a-b reflection.
No centered/L2/FCLT statement is assumed from these elementary identities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot

def printedStationaryLabelDensity (a b : ℝ) : ℝ :=
  if 0<a ∧ 0<b ∧ a+b<Real.pi then
    (-2/Real.cos WP.firstJ₀Zero)*Fcrit b*H a*H (Real.pi-a-b) else 0

lemma stationaryLabelDensity_eq_printed_ae :
    (fun ab : ℝ×ℝ => stationaryLabelDensity ab.1 ab.2) =ᵐ[volume]
      (fun ab => printedStationaryLabelDensity ab.1 ab.2) := by
  have hn : ∀ᵐ x : ℝ ∂volume, x≠0 := by
    rw [ae_iff]
    simp
  have ha : ∀ᵐ ab : ℝ×ℝ ∂volume, ab.1≠0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hn
  have hb : ∀ᵐ ab : ℝ×ℝ ∂volume, ab.2≠0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hn
  filter_upwards [ha,hb] with ab ha hb
  have he : (0≤ab.1 ∧ 0≤ab.2 ∧ ab.1+ab.2<Real.pi) ↔
      (0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi) := by
    exact and_congr (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm ha)))
      (and_congr (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hb))) Iff.rfl)
  simp only [stationaryLabelDensity,printedStationaryLabelDensity,he]

/-- Exact actual law with the source's strict a,b>0 notation. -/
theorem actual_printed_stationary_label_law : stationaryLabelLaw=
    volume.withDensity (fun ab : ℝ×ℝ => ENNReal.ofReal (printedStationaryLabelDensity ab.1 ab.2)) := by
  rw [actual_stationary_label_law]
  exact withDensity_congr_ae (stationaryLabelDensity_eq_printed_ae.fun_comp ENNReal.ofReal)

lemma stationaryLabelDensity_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a+b<Real.pi) :
    0 < stationaryLabelDensity a b := by
  rw [stationaryLabelDensity,ite_eq_left ⟨ha.le,hb.le,hab⟩]
  have hq : 0<(-2/Real.cos WP.firstJ₀Zero) := div_pos_of_neg_of_neg (by norm_num) actual_cos_first_zero_neg
  exact mul_pos (mul_pos (mul_pos hq (criticalF_native_pos b ⟨hb.le,by linarith⟩))
    (criticalH_native_pos a ⟨ha.le,by linarith⟩))
    (criticalH_native_pos (Real.pi-a-b) ⟨by linarith,by linarith⟩)

lemma stationaryLabelDensity_bounded :
    ∃ D : ℝ, 0<D ∧ ∀ a b : ℝ, stationaryLabelDensity a b≤D := by
  obtain ⟨_cF,CF,_hcF,hCF,hF⟩ := actual_critical_function_bounds_closed
  obtain ⟨_cH,CH,_hcH,hCH,hH⟩ := actual_H_linear_boundary_bounds_closed
  let Q : ℝ := -2/Real.cos WP.firstJ₀Zero
  have hQ : 0<Q := div_pos_of_neg_of_neg (by norm_num) actual_cos_first_zero_neg
  let B : ℝ := CH*Real.pi
  have hB : 0<B := mul_pos hCH Real.pi_pos
  refine ⟨Q*CF*B*B,by positivity,?_⟩
  intro a b
  unfold stationaryLabelDensity
  split_ifs with h
  · have ha : a∈Icc (0 : ℝ) Real.pi := ⟨h.1,by linarith [h.2.1,h.2.2]⟩
    have hb : b∈Icc (0 : ℝ) Real.pi := ⟨h.2.1,by linarith [h.1,h.2.2]⟩
    have hc : Real.pi-a-b∈Icc (0 : ℝ) Real.pi := ⟨by linarith [h.2.2],by linarith [h.1,h.2.1]⟩
    have hHa : H a≤B := (hH a ha).2.trans (by dsimp [B];nlinarith [h.1])
    have hHc : H (Real.pi-a-b)≤B := (hH _ hc).2.trans (by dsimp [B];nlinarith [hc.1])
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (hF b hb).2 hQ.le) hHa
        (actual_H_nonneg_closed a ha) (mul_nonneg hQ.le hCF.le))
      hHc (actual_H_nonneg_closed _ hc) (by positivity)
  · exact (by positivity : 0≤Q*CF*B*B)

lemma stationaryLabelDensity_reflection (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hab : a+b<Real.pi) :
    stationaryLabelDensity (Real.pi-a-b) b=stationaryLabelDensity a b := by
  have hc : 0<Real.pi-a-b := by linarith
  have he : (Real.pi-a-b)+b<Real.pi := by linarith
  rw [stationaryLabelDensity,ite_eq_left ⟨hc.le,hb.le,he⟩,
    stationaryLabelDensity,ite_eq_left ⟨ha.le,hb.le,hab⟩,
    show Real.pi-(Real.pi-a-b)-b=a by ring]
  ring

lemma actual_step_increment_pair (s : SpineStep) :
    stepLabelIncrement s=leftLabelIncrement (labelPair s).1 (labelPair s).2 := by
  simp only [stepLabelIncrement,leftLabelIncrement,labelPair,add_comm]

lemma actual_increment_reflection (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hab : a+b<Real.pi) :
    leftLabelIncrement (Real.pi-a-b) b= -leftLabelIncrement a b := by
  have hsa : Real.sin a≠0 := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have hsab : Real.sin (a+b)≠0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) hab).ne'
  unfold leftLabelIncrement
  rw [show Real.pi-a-b=Real.pi-(a+b) by ring,Real.sin_pi_sub,
    show Real.pi-(a+b)+b=Real.pi-a by ring,Real.sin_pi_sub,
    Real.log_div hsab hsa,Real.log_div hsa hsab]
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
