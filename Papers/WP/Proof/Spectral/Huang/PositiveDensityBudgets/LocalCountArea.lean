import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCount
import Papers.WP.Proof.Spectral.CriticalMatching.FixedTypeIntegrability.SourcePrefix

/-! Equation (V.6) from the full small spectrum bound on the original source lift. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.PositiveBudgets
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.AmbientSpectral
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.FixedTypeIntegrability WP.V5.Spectral.DetectorProof
open MeasureTheory Set Filter
open scoped ENNReal
universe u v w

/-- A uniform genus threshold and a single constant for all t below 1/4.
The catalogue is only used to establish measurability of the actual prefix. -/
theorem compact_actual_positive_local_count_of_area
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ t : ℝ, t < 1 / 4 →
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, (n : ℝ) / (g : ℝ) ∈ K → ∀ hs : Stable g n,
      Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
          {e | e.val ≤ t}) ∧
      Integrable (fun X : G.Moduli g n (fun _ => 0) =>
        (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
          {e | e.val ≤ t}).toReal) (wpProbability G g n) ∧
      (∫ X : G.Moduli g n (fun _ => 0),
        (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
          {e | e.val ≤ t}).toReal ∂wpProbability G g n) ≤ C * (g : ℝ) := by
  obtain ⟨_, U, _, hU, hbox⟩ := compact_positive_bounds K hK hpos
  refine ⟨2 + U, by linarith, 3, le_rfl, ?_⟩
  intro t ht g hg n hnk hs
  have hg' : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hub := (div_le_iff₀ hg').mp (hbox _ hnk).2
  let F := fun X : G.Moduli g n (fun _ => 0) =>
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
      {e | e.val ≤ t}
  have hm : Measurable F := by
    have he : F = fun X => (huangPositiveCount S X t : ℝ≥0∞) :=
      funext fun X => actual_prefix_eq_count A B W S RH hGraph g n hs X t ht
    rw [he]
    exact (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
      (measurable_positiveCount S g n t)
  have hbound (X) : (F X).toReal ≤ (2 + U) * (g : ℝ) := by
    have htotal := actual_low_total_le W hGraph g n hs X
    have hle : F X ≤ ENNReal.ofReal (2 * (g : ℝ) - 2 + (n : ℝ)) :=
      (measure_mono (subset_univ _)).trans htotal
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
    have hn0 : (0 : ℝ) ≤ n := by positivity
    rw [ENNReal.toReal_ofReal (by linarith only [hg3, hn0])] at h
    linarith only [h, hub]
  have hprob : wpProbability G g n univ ≤ 1 := by
    rw [wpProbability, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  let _ : IsFiniteMeasure (wpProbability G g n) := ⟨hprob.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable (fun X => (F X).toReal) (wpProbability G g n) := by
    apply (integrable_const ((2 + U) * (g : ℝ))).mono' hm.ennreal_toReal.aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact hbound X
  refine ⟨hm, hi, (integral_mono hi (integrable_const ((2 + U) * (g : ℝ))) hbound).trans ?_⟩
  rw [integral_const, smul_eq_mul]
  apply mul_le_of_le_one_left (by positivity)
  simpa only [measureReal_def, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top hprob

end WP.V5.Spectral.PositiveBudgets
