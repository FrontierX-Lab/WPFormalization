import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.SineFibres

/-! Actual whole-step noncoboundary, including both orientations and complete
finite side trees. The correction depends only on parent/next angle; sibling
variation cannot be cancelled. No variance claim is a model/source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryNoncoboundary
open Common Common.Followup TerminalDictionary SpineKernel
open StationaryLabelPair StationaryLabelMean StationaryConditionalMean

def nextAngle (s : SpineStep) : SpineType := validAngle (continuationType s)

lemma measurable_nextAngle : Measurable nextAngle :=
  measurable_validAngle.comp measurable_snd.fst.snd

def correctedIncrement (g : SpineType → ℝ) (p : SpineType×SpineStep) : ℝ :=
  stepLabelIncrement p.2+g (nextAngle p.2)-g p.1

lemma measurable_correctedIncrement (g : SpineType → ℝ) (hg : Measurable g) :
    Measurable (correctedIncrement g) :=
  ((StationaryLabelL2.measurable_actual_step_increment.comp measurable_snd).add
    (hg.comp (measurable_nextAngle.comp measurable_snd))).sub (hg.comp measurable_fst)

lemma angle_label_nonzero (c : ℝ → ℝ) (hc : Measurable c) :
    ∀ᵐ ab : ℝ×ℝ ∂volume, 0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi →
      leftLabelIncrement ab.1 ab.2+c ab.1≠0 := by
  have hdom : MeasurableSet {ab : ℝ×ℝ | 0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi} := by
    measurability
  have hn : MeasurableSet {ab : ℝ×ℝ | leftLabelIncrement ab.1 ab.2+c ab.1≠0} :=
    (measurableSet_eq_fun (measurable_pair_increment.add (hc.comp measurable_fst)) measurable_const).compl
  have hp : MeasurableSet {ab : ℝ×ℝ | 0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi →
      leftLabelIncrement ab.1 ab.2+c ab.1≠0} := by
    convert hdom.compl.union hn using 1
    ext ab
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq]
    tauto
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hp).mpr
  apply ae_of_all
  intro a
  by_cases ha : 0<a ∧ a<Real.pi
  · filter_upwards [sibling_zero_set_ae a (c a) ha.1 ha.2] with b hb hab
    exact hb hab.2.1 hab.2.2
  · exact ae_of_all _ (fun b hab => False.elim (ha ⟨hab.1,by linarith [hab.2.1,hab.2.2]⟩))

lemma actual_step_label_density_map (θ : SpineType) :
    (actualStepKernel θ).map labelPair=
      volume.withDensity (fun ab : ℝ×ℝ => ENNReal.ofReal (2*orientedSplitDensity θ.val ab.2 ab.1)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_labelPair,
    actualStepKernel_apply,actual_step_pair_density_lintegral _ f hf,
    lintegral_withDensity_eq_lintegral_mul volume
      (f:=fun ab : ℝ×ℝ => ENNReal.ofReal (2*orientedSplitDensity θ.val ab.2 ab.1))
      (measurable_oriented_pair_density.comp (measurable_const.prodMk measurable_id)) hf]
  rfl

/-- Every fixed actual parent theta, including0. The positive-angle boundary
is removed only as its true Lebesgue null hyperplanes. -/
theorem actual_step_correction_nonzero (θ : SpineType) (g : SpineType → ℝ) (hg : Measurable g) :
    ∀ᵐ s ∂actualStepKernel θ, correctedIncrement g (θ,s)≠0 := by
  let c : ℝ → ℝ := fun a => g (validAngle a)-g θ
  have hc : Measurable c := (hg.comp measurable_validAngle).sub_const _
  have hp : ∀ᵐ ab ∂(actualStepKernel θ).map labelPair,
      leftLabelIncrement ab.1 ab.2+c ab.1≠0 := by
    rw [actual_step_label_density_map,ae_withDensity_iff
      (f:=fun ab : ℝ×ℝ => ENNReal.ofReal (2*orientedSplitDensity θ.val ab.2 ab.1))
      (measurable_oriented_pair_density.comp (measurable_const.prodMk measurable_id))]
    have hzero : ∀ᵐ x : ℝ ∂volume, x≠0 := by rw [ae_iff];simp
    have hfst : ∀ᵐ ab : ℝ×ℝ ∂volume, ab.1≠0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae hzero
    have hsnd : ∀ᵐ ab : ℝ×ℝ ∂volume, ab.2≠0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hzero
    filter_upwards [angle_label_nonzero c hc,hfst,hsnd] with ab hab ha hb hn
    have hd : 0≤ab.2 ∧ 0≤ab.1 ∧ θ.val<ab.2+ab.1 ∧ ab.2+ab.1<Real.pi := by
      by_contra h
      exact hn (by rw [orientedSplitDensity,ite_eq_right h,mul_zero,ENNReal.ofReal_zero])
    exact hab ⟨lt_of_le_of_ne hd.2.1 (Ne.symm ha),lt_of_le_of_ne hd.1 (Ne.symm hb),by linarith [hd.2.2.2]⟩
  have hs := ae_of_ae_map measurable_labelPair.aemeasurable hp
  filter_upwards [hs] with s hs
  change stepLabelIncrement s+g (validAngle (continuationType s))-g θ≠0
  rw [actual_step_increment_pair]
  exact (by simpa only [c,labelPair,sub_eq_add_neg,add_assoc] using hs)

/-- Same actual stationary parent/full-step law, rather than an assumed
conditional-variance property. -/
theorem actual_parent_correction_nonzero (g : SpineType → ℝ) (hg : Measurable g) :
    ∀ᵐ p ∂parentStepLaw, correctedIncrement g p≠0 :=
  Measure.ae_compProd_of_ae_ae ((measurableSet_eq_fun (measurable_correctedIncrement g hg)
    measurable_const).compl) (ae_of_all _ (fun θ => actual_step_correction_nonzero θ g hg))

end WP.V5.Brownian.BC.StationaryNoncoboundary
