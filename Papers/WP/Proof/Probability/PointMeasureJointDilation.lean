import Papers.WP.Proof.Probability.PointMeasureDilation
import Papers.WP.Proof.Probability.CompactVaguePairingLocalization
import Papers.WP.Proof.Probability.JointFiniteMeasureIntegral

/-!
Joint continuity of the actual positive dilation action. A neighborhood of a
strictly positive scale has a common compact inverse support for each test.
The original measure pushforward and compact-test vague topology are retained.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set
open scoped _root_.Topology CompactlySupported NNReal ENNReal

def dilationPairingTest (f : C_c(ℝ≥0, ℝ)) :
    BoundedContinuousFunction (PositiveScale × ℝ≥0) ℝ :=
  f.toBoundedContinuousFunction.compContinuous
    ⟨fun p => p.1.val * p.2, (continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

@[simp] theorem dilationPairingTest_apply (f : C_c(ℝ≥0, ℝ)) (a : PositiveScale) (x : ℝ≥0) :
    dilationPairingTest f (a, x) = f (a.val * x) := rfl

theorem localized_dilation_pairing_continuous (χ : C_c(ℝ≥0, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (f : C_c(ℝ≥0, ℝ)) :
    Continuous (fun p : PositiveScale × PointMeasure ℝ≥0 =>
      ∫ x, f (p.1.val * x) ∂(compactVagueLocalization χ p.2 : Measure ℝ≥0)) := by
  have h := (continuous_integral_parameter_finiteMeasure (dilationPairingTest f)).comp
    (continuous_fst.prodMk ((compactVagueLocalization_continuous χ hχ).comp continuous_snd))
  exact h

theorem dilation_pairing_continuousAt (f : C_c(ℝ≥0, ℝ))
    (p : PositiveScale × PointMeasure ℝ≥0) :
    ContinuousAt (fun q : PositiveScale × PointMeasure ℝ≥0 =>
      ∫ x, f (q.1.val * x) ∂q.2.toMeasure) p := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.bddAbove
  let b : ℝ≥0 := p.1.val / 2
  have hb : 0 < b := div_pos p.1.property (by norm_num)
  have hba : b < p.1.val := div_lt_self p.1.property (by norm_num)
  obtain ⟨χ, hχ, hone⟩ := exists_compactVagueCutoff
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (R / b)))
  have heq (a : PositiveScale) (ha : b ≤ a.val) (ξ : PointMeasure ℝ≥0) :
      (∫ x, f (a.val * x) ∂(compactVagueLocalization χ ξ : Measure ℝ≥0)) =
        ∫ x, f (a.val * x) ∂ξ.toMeasure := by
    apply compactVagueLocalization_integral_eq χ hχ
    intro x hx
    apply hone
    refine ⟨zero_le, (le_div_iff₀ hb).mpr ?_⟩
    calc
      x * b ≤ x * a.val := mul_le_mul_of_nonneg_left ha zero_le
      _ = a.val * x := mul_comm _ _
      _ ≤ R := hR (subset_tsupport f hx)
  have hopen : IsOpen {q : PositiveScale × PointMeasure ℝ≥0 | b < q.1.val} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  apply (localized_dilation_pairing_continuous χ hχ f).continuousAt.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hba] with q hq
  exact (heq q.1 hq.le q.2).symm

theorem pointMeasureDilation_integral (a : PositiveScale) (ξ : PointMeasure ℝ≥0)
    (f : C_c(ℝ≥0, ℝ)) :
    (∫ x, f x ∂(pointMeasureDilation a ξ).toMeasure) =
      ∫ x, f (a.val * x) ∂ξ.toMeasure := by
  rw [pointMeasureDilation_toMeasure]
  exact integral_map (measurable_const.mul measurable_id).aemeasurable
    f.continuous.aestronglyMeasurable

theorem pointMeasure_nnreal_dilation_joint_continuous_proved :
    Continuous (fun p : PositiveScale × PointMeasure ℝ≥0 => pointMeasureDilation p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  change Continuous (fun p : PositiveScale × PointMeasure ℝ≥0 =>
    ∫ x, f x ∂(pointMeasureDilation p.1 p.2).toMeasure)
  simp_rw [pointMeasureDilation_integral]
  exact continuous_iff_continuousAt.mpr (dilation_pairing_continuousAt f)


end WP.Probability
