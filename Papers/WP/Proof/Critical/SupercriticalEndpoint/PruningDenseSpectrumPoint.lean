import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Probability.PointMeasureDilation
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge

/-! The literal positive source spectrum at the scale PS of (18.7).
The existing source point measure at A_g supplies its measurability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set MeasureTheory WP.External WP.Probability
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount
open scoped NNReal ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

private lemma physicalP_pos : 0 < physicalP := by
  unfold physicalP
  positivity

private lemma supercriticalScale_pos (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    0 < supercriticalScale P g n := by
  unfold supercriticalScale
  exact mul_pos physicalP_pos (Real.sqrt_pos.mpr
    (mul_pos (pantsScale_positive g n hg hn) (dense_parameters_positive P g n hg hn).2.2.2.1))

private lemma stable_of_dense_prefix {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n) : WP.Stable g n := by
  unfold WP.Stable
  omega

/-- The positive deterministic map from the source scale A_g to PS. -/
def denseSpectrumScaleRatio (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) : PositiveScale :=
  ⟨Real.toNNReal (physicalP * denseS P g n / supercriticalScale P g n),
    Real.toNNReal_pos.mpr (div_pos (mul_pos physicalP_pos
      (dense_parameters_positive P g n hg hn).2.2.2.2) (supercriticalScale_pos g n hg hn))⟩

/-- The entire original below-quarter positive spectrum, at PS. The
empty finite prefix outside the stable dense regime is irrelevant to the limit. -/
def sourceDenseSpectrumPoint (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 :=
  if h : 1 ≤ g ∧ 2 ≤ n then
    let hs := stable_of_dense_prefix h.1 h.2
    pointMeasureDilation (denseSpectrumScaleRatio (P := P) g n h.1 h.2)
      (actualScaledPoint (literalFamily W hGraph g n hs) P g n (R.scaledCounting g n hs) X)
  else emptyPointMeasure

theorem sourceDenseSpectrumPoint_measurable (g n : ℕ) :
    Measurable (sourceDenseSpectrumPoint W hGraph R g n) := by
  classical
  by_cases h : 1 ≤ g ∧ 2 ≤ n
  · let hs := stable_of_dense_prefix h.1 h.2
    let a := denseSpectrumScaleRatio (P := P) g n h.1 h.2
    have he : sourceDenseSpectrumPoint W hGraph R g n = (fun X =>
        pointMeasureDilation a
          (actualScaledPoint (literalFamily W hGraph g n hs) P g n (R.scaledCounting g n hs) X)) := by
      funext X
      rw [sourceDenseSpectrumPoint, dite_eq_left h]
    rw [he]
    exact (pointMeasureDilation_continuous_fixed a).measurable.comp
      (R.scaledMeasurable g n hs)
  · have he : sourceDenseSpectrumPoint W hGraph R g n = fun _ => emptyPointMeasure := by
      funext X
      rw [sourceDenseSpectrumPoint, dite_eq_right h]
    rw [he]
    exact measurable_const

/-- The inclusive PS prefix is exactly the Q.14 count, on the same
source lift and with the same multiplicities. -/
theorem sourceDenseSpectrumPoint_prefix_measure (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) :
    let hs := stable_of_dense_prefix hg hn
    (sourceDenseSpectrumPoint W hGraph R g n X).toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g n)} := by
  dsimp only
  let hs := stable_of_dense_prefix hg hn
  let a := denseSpectrumScaleRatio (P := P) g n hg hn
  let A₀ := supercriticalScale P g n
  let F := literalFamily W hGraph g n hs
  have hp := (dense_parameters_positive P g n hg hn).2.2.2.2
  have hPS : 0 < physicalP * denseS P g n := mul_pos physicalP_pos hp
  have hA : 0 < A₀ := supercriticalScale_pos g n hg hn
  rw [sourceDenseSpectrumPoint, dite_eq_left ⟨hg, hn⟩, pointMeasureDilation_toMeasure]
  change ((actualLowVariable F X).map
    (scaleEnergy A₀ hA.le)).map (fun x : ℝ≥0 => a.val * x) (Iic t) = _
  have hm₁ : Measurable (fun x : ℝ≥0 => a.val * x) :=
    measurable_const.mul measurable_id
  have hm₂ : Measurable (scaleEnergy A₀ hA.le) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  rw [Measure.map_apply hm₁ measurableSet_Iic,
    Measure.map_apply hm₂ (hm₁ measurableSet_Iic)]
  change actualLowVariable F X _ = actualLowVariable F X _
  congr 1
  ext z
  change a.val * scaleEnergy A₀ hA.le z ≤ t ↔
    z.val ≤ (t : ℝ) / (physicalP * denseS P g n)
  rw [← NNReal.coe_le_coe, NNReal.coe_mul]
  change ((a.val : ℝ≥0) : ℝ) * (A₀ * z.val) ≤ (t : ℝ) ↔ _
  rw [show ((a.val : ℝ≥0) : ℝ) = physicalP * denseS P g n / A₀ from
    Real.coe_toNNReal _ (div_nonneg hPS.le hA.le)]
  have he : physicalP * denseS P g n / A₀ * (A₀ * z.val) =
      z.val * (physicalP * denseS P g n) := by
    field_simp [hA.ne']
  rw [he, le_div_iff₀ hPS]

end WP.V5.Stage1.PruningCapScoreComparison
