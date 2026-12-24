import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedLifetime

/-! The full angle-zero contour lifetime is read from the exact original
WP encoding. Its weak convergence is the first marginal of the original
joint height and raw-label convergence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure

local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

/-- The full original WP contour lifetime has exactly the original
fixed-size angle-zero height law. -/
theorem actual_finite_wp_angle_zero_contour_lifetime
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) :
    (wpProbability G 0 (N + 2)).map
      (fun X => finiteNormalizedContourHeight ((actualFiniteWPDictionary W).encode X).1) =
    (strictFiniteBCTreeLaw N).map (fun t => finiteNormalizedContourHeight t.val) := by
  have hStable := hs
  unfold WP.Stable at hStable
  let f (X : G.Moduli 0 (N + 2) (fun _ => 0)) := ((actualFiniteWPDictionary W).encode X).1
  have hf : Measurable f := measurable_fst.comp (actualFiniteWPDictionary W).measurable_encode
  have hh := measurable_finiteNormalizedContourHeight
  change (wpProbability G 0 (N + 2)).map (finiteNormalizedContourHeight ∘ f) =
    (strictFiniteBCTreeLaw N).map (finiteNormalizedContourHeight ∘ Subtype.val)
  rw [←Measure.map_map hh hf,←Measure.map_map hh measurable_subtype_coe,
    actual_finite_wp_angle_zero_probability W,strictFiniteBCTreeLaw_map_val N (by omega)]

/-- The probability law of the original full WP contour lifetime. -/
def actualFiniteWPContourLifetimeProbability (W : ClassicalWPTypeSource B 0 (N + 2) hs) :
    ProbabilityMeasure C(I, ℝ) := by
  have hStable := hs
  unfold WP.Stable at hStable
  refine ⟨(wpProbability G 0 (N + 2)).map
    (fun X => finiteNormalizedContourHeight ((actualFiniteWPDictionary W).encode X).1),?_⟩
  rw [actual_finite_wp_angle_zero_contour_lifetime W]
  exact ((strictFiniteBCTreeProbability N (by omega)).map
    (fun t => finiteNormalizedContourHeight t.val)).property

/-- The full WP contour lifetime is the first projection of the exact
original finite raw height and label observation. -/
theorem actual_finite_wp_contour_lifetime_raw_first
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 0 < N) :
    actualFiniteWPContourLifetimeProbability W =
      ((strictFiniteBCTreeProbability N hN).map (actualRawCodingObservation N)).map Prod.fst := by
  apply ProbabilityMeasure.toMeasure_injective
  change (wpProbability G 0 (N + 2)).map
      (fun X => finiteNormalizedContourHeight ((actualFiniteWPDictionary W).encode X).1) =
    ((strictFiniteBCTreeLaw N).map (actualRawCodingObservation N)).map Prod.fst
  rw [Measure.map_map measurable_fst (measurable_actualRawCodingObservation N)]
  exact actual_finite_wp_angle_zero_contour_lifetime W

/-- The original angle-zero joint coding limit implies the full actual
WP lifetime limit on the same normalized finite Brownian snake. -/
theorem actual_finite_wp_contour_lifetime_tendsto_of_original_coding
    (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (by unfold WP.Stable; omega))
    (hCoding : OriginalBC24RawCodingLimit) :
    Tendsto (fun k => actualFiniteWPContourLifetimeProbability (W k)) atTop
      (𝓝 (normalizedFiniteSnakeLaw.map (fun q =>
        (originalBCContourHeightScale • q.1).comp contourIntervalInclusion))) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hCoding continuous_fst
  have hLaw (k : ℕ) := actual_finite_wp_contour_lifetime_raw_first (W k) (Nat.succ_pos k)
  apply Tendsto.congr' (Eventually.of_forall fun k => (hLaw k).symm) at h
  convert h using 1
  apply congrArg nhds
  apply ProbabilityMeasure.toMeasure_injective
  change normalizedFiniteSnakeLaw.toMeasure.map
      (fun q => (originalBCContourHeightScale • q.1).comp contourIntervalInclusion) =
    (normalizedFiniteSnakeLaw.toMeasure.map (originalRawCodingLimit
      (fun q => originalBCContourHeightScale • q.1) (fun q => (2 * cWP) • q.2))).map Prod.fst
  have hm : Measurable (originalRawCodingLimit (fun q : LifetimeLabelPaths =>
      originalBCContourHeightScale • q.1) (fun q => (2 * cWP) • q.2)) :=
    measurable_originalRawCodingLimit _ _
      ((continuous_const_smul _).measurable.comp measurable_fst)
      ((continuous_const_smul _).measurable.comp measurable_snd)
  rw [Measure.map_map measurable_fst hm]
  rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
