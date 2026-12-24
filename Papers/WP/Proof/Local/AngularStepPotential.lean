import Papers.WP.Proof.Local.AngularRowMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.NextMarginal
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.HalfType

/-! A bounded potential centered at the half-angle where the next block starts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary

def potentialCenter (e : ℝ) :=
  actualRegularizedLogSine e halfType + actualRegularizedPoissonRatio e halfType

def angularPotential (e : ℝ) (x : SpineType) :=
  actualRegularizedLogSine e x + actualRegularizedPoissonRatio e x - potentialCenter e

def angularStep (e : ℝ) (s : SpineStep) :=
  actualRegularizedLogSine e (peakPair s).1 - actualRegularizedLogSine e (peakPair s).2

def compensatedStep (e : ℝ) (s : SpineStep) :=
  angularStep e s + angularPotential e (nextAngle s)

theorem angularPotential_half (e : ℝ) : angularPotential e halfType = 0 :=
  sub_self _

theorem measurable_angularPotential {e : ℝ} (he : 0 < e) : Measurable (angularPotential e) :=
  (((continuous_regularizedLogSine he).measurable.comp measurable_subtype_coe).add
    ((measurable_actualRegularizedPoissonRatio he).comp measurable_subtype_coe)).sub
      measurable_const

theorem measurable_angularStep {e : ℝ} (he : 0 < e) : Measurable (angularStep e) :=
  ((continuous_regularizedLogSine he).measurable.comp measurable_peakPair.fst).sub
    ((continuous_regularizedLogSine he).measurable.comp measurable_peakPair.snd)

theorem measurable_compensatedStep {e : ℝ} (he : 0 < e) : Measurable (compensatedStep e) :=
  (measurable_angularStep he).add ((measurable_angularPotential he).comp measurable_nextAngle)

theorem angular_potential_bounds {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |angularPotential e x| ≤ C) ∧
      (∀ s, |angularStep e s| ≤ C) ∧ (∀ s, |compensatedStep e s| ≤ C) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) Real.pi) (continuous_regularizedLogSine he).continuousOn
  obtain ⟨G,hG,hg⟩ := actualRegularizedPoissonRatio_bounded he
  have hl (x : ℝ) : |actualRegularizedLogSine e x| ≤ L := by
    have hz := hL (Real.arcsin |Real.sin x|) ⟨Real.arcsin_nonneg.mpr (abs_nonneg _),
      (Real.arcsin_le_pi_div_two _).trans (half_le_self Real.pi_pos.le)⟩
    rw [Real.norm_eq_abs,actualRegularizedLogSine,
      Real.sin_arcsin (by linarith [abs_nonneg (Real.sin x)]) (Real.abs_sin_le_one x),
      sq_abs] at hz
    exact hz
  have hn := (abs_nonneg _).trans (hl 0)
  let B := L + G + |potentialCenter e|
  have hb : 0 ≤ B := by unfold B; positivity
  have hp (x : SpineType) : |angularPotential e x| ≤ B :=
    (abs_sub _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add (hl x) (hg x x.property))) _)
  have hs (s : SpineStep) : |angularStep e s| ≤ L+L :=
    (abs_sub _ _).trans (add_le_add (hl _) (hl _))
  exact ⟨L+L+B,by positivity,fun x => (hp x).trans (by linarith),
    fun s => (hs s).trans (by linarith),
    fun s => (abs_add_le _ _).trans (add_le_add (hs s) (hp _))⟩

theorem nextAngle_valid {θ : ℝ} {s : SpineStep} (hs : ValidStep θ s) :
    (nextAngle s).val = (peakPair s).2 := by
  rw [nextAngle,validAngle_of_valid _ (show continuationType s ∈ Ico 0 Real.pi from
    (valid_peakPair hs).2)]
  rfl

theorem compensatedStep_decomposition {θ : ℝ} {s : SpineStep} (hs : ValidStep θ s)
    (e : ℝ) (x : SpineType) :
    compensatedStep e s = peakDifference e x s + continuingRatio e s +
      (actualRegularizedLogSine e x - potentialCenter e) := by
  unfold compensatedStep angularStep angularPotential peakDifference continuingRatio
  rw [nextAngle_valid hs]
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
