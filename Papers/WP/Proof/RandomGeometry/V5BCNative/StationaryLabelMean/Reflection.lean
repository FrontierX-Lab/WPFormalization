import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.PrintedDensity
import Mathlib.MeasureTheory.Group.Prod

/-! Genuine reflection invariance of the SAME actual stationary pair law.
The volume-preserving map is an explicit involutive affine shear. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelMean
open Common StationaryLabelPair

def reflectPair (ab : ℝ×ℝ) : ℝ×ℝ := (Real.pi-ab.1-ab.2,ab.2)

lemma reflectPair_involutive : Function.Involutive reflectPair := by
  intro ab
  apply Prod.ext
  · dsimp [reflectPair];ring
  · rfl

lemma measurable_reflectPair : Measurable reflectPair :=
  ((measurable_const.sub measurable_fst).sub measurable_snd).prodMk measurable_snd

def reflectEquiv : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) where
  toFun:=reflectPair
  invFun:=reflectPair
  left_inv:=reflectPair_involutive
  right_inv:=reflectPair_involutive
  measurable_toFun:=measurable_reflectPair
  measurable_invFun:=measurable_reflectPair

lemma measurableEmbedding_reflectPair : MeasurableEmbedding reflectPair :=
  reflectEquiv.measurableEmbedding

lemma reflectPair_volume_preserving : MeasurePreserving reflectPair volume volume := by
  have hsk : MeasurePreserving (fun q : ℝ×ℝ => (q.1,Real.pi-q.2-q.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun b a : ℝ => Real.pi-a-b) ?_ ?_
    · exact (measurable_const.sub measurable_snd).sub measurable_fst
    · exact Filter.Eventually.of_forall (fun b => by
      rw [show (fun a : ℝ => Real.pi-a-b)=(fun a => (Real.pi-b)-a) by funext a;ring]
      exact (volume.measurePreserving_sub_left (Real.pi-b)).map_eq)
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp (hsk.comp Measure.measurePreserving_swap)

lemma printed_density_reflect (ab : ℝ×ℝ) :
    printedStationaryLabelDensity (reflectPair ab).1 (reflectPair ab).2=
      printedStationaryLabelDensity ab.1 ab.2 := by
  have he : (0<Real.pi-ab.1-ab.2 ∧ 0<ab.2 ∧ (Real.pi-ab.1-ab.2)+ab.2<Real.pi) ↔
      (0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi) := by
    constructor <;> intro h <;> refine ⟨?_,h.2.1,?_⟩ <;> linarith [h.1,h.2.2]
  unfold printedStationaryLabelDensity reflectPair
  dsimp only
  simp only [he]
  split_ifs
  · rw [show Real.pi-(Real.pi-ab.1-ab.2)-ab.2=ab.1 by ring]
    ring
  · rfl

lemma measurable_printed_density : Measurable
    (fun ab : ℝ×ℝ => ENNReal.ofReal (printedStationaryLabelDensity ab.1 ab.2)) := by
  have hdom : MeasurableSet {ab : ℝ×ℝ | 0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi} := by
    measurability
  unfold printedStationaryLabelDensity
  exact (Measurable.ite hdom
    ((((Common.Followup.measurable_Fcrit.comp measurable_snd).const_mul _).mul
      (Common.Followup.measurable_H.comp measurable_fst)).mul
      (Common.Followup.measurable_H.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))
    measurable_const).ennreal_ofReal

/-- Actual pair law invariance, proved by change of variables. -/
theorem actual_pair_reflection :
    MeasurePreserving reflectPair stationaryLabelLaw stationaryLabelLaw := by
  refine ⟨measurable_reflectPair,?_⟩
  rw [actual_printed_stationary_label_law]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_reflectPair,
    lintegral_withDensity_eq_lintegral_mul volume measurable_printed_density
      (g:=fun ab => f (reflectPair ab)) (hf.comp measurable_reflectPair),
    lintegral_withDensity_eq_lintegral_mul volume measurable_printed_density hf]
  have h := reflectPair_volume_preserving.lintegral_comp (measurable_printed_density.mul hf)
  simpa only [Pi.mul_apply,printed_density_reflect] using h

end WP.V5.Brownian.BC.StationaryLabelMean
