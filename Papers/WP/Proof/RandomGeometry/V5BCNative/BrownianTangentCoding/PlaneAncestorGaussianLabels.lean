import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeLabelKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneAncestorCuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw
import Papers.WP.Proof.Probability.StandardWiener

/-! Labels on the literal right last-exit line of the original plane
lifetime have the standard Wiener distributions in ancestor height. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

theorem planeAncestorRight_covariance (X : C(ℝ, ℝ)) (h₀ : X 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop) (x y : ℝ≥0) :
    planeLifetimeCovariance X (planeAncestorRight X x) (planeAncestorRight X y) = min (x : ℝ) y := by
  have hOrder (s t : ℝ≥0) (hst : (s : ℝ) ≤ t) :
      planeLifetimeCovariance X (planeAncestorRight X s) (planeAncestorRight X t) = s := by
    let l := planeAncestorRight X s
    let r := planeAncestorRight X t
    obtain ⟨_, hl, _, hL, hAbove⟩ := planeAncestorCut_spec X h₀ hBot hTop s.property
    obtain ⟨_, hr, _, _, _⟩ := planeAncestorCut_spec X h₀ hBot hTop t.property
    have hlr := (planeAncestorCut_nested X h₀ hBot hTop s.property hst).2
    change 0 ≤ l at hl
    change 0 ≤ r at hr
    change l ≤ r at hlr
    change X l = (s : ℝ) at hL
    change sInf (X '' planeLifetimeInterval l r) = (s : ℝ)
    rw [planeLifetimeInterval, ite_eq_left (mul_nonneg hl hr), uIcc_of_le hlr]
    have hNonempty : (X '' Icc l r).Nonempty := ⟨s, l, ⟨le_rfl, hlr⟩, hL⟩
    refine le_antisymm (csInf_le (isCompact_Icc.image X.continuous).bddBelow ?_) (le_csInf hNonempty ?_)
    · exact ⟨l, ⟨le_rfl, hlr⟩, hL⟩
    · rintro _ ⟨u, hu, rfl⟩
      rcases lt_or_eq_of_le hu.1 with h | h
      · exact (hAbove u (Or.inr h)).le
      · rw [← h, hL]
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [hOrder x y h, min_eq_left h]
  · rw [planeLifetimeCovariance_comm, hOrder y x h, min_eq_right h]

/-- The literal ancestor labels in the original plane Gaussian kernel
have all finite-dimensional distributions of standard Brownian motion. -/
theorem planeAncestorLabels_hasLaw_wiener (X : PlaneSnakeHolderLifetime)
    (hBot : Tendsto X.val atBot atTop) (hTop : Tendsto X.val atTop atTop) (J : Finset ℝ≥0) :
    HasLaw (fun Z : C(ℝ, ℝ) => J.restrict (fun h => Z (planeAncestorRight X.val h)))
      (standardWienerPathLaw.toMeasure.map (fun B : C(ℝ≥0, ℝ) => J.restrict B)) (planeSnakeLabelKernel X) := by
  obtain ⟨hG, hMean, hCov⟩ := planeSnakeLabelKernel_moments X
  have hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  refine ⟨(measurable_pi_iff.mpr fun h => ContinuousMap.measurable_eval _).aemeasurable, ?_⟩
  refine gaussian_finite_law_eq_of_moments (planeSnakeLabelKernel X) standardWienerPathLaw.toMeasure
    (fun (h : ℝ≥0) (Z : C(ℝ, ℝ)) => Z (planeAncestorRight X.val h))
    (fun h (B : C(ℝ≥0, ℝ)) => B h) ?_ hW.isGaussianProcess ?_ ?_ J
  · exact hG.comp_right (fun h : ℝ≥0 => planeAncestorRight X.val h)
  · intro h
    rw [hMean, hW.integral_eval]
  · intro s t
    rw [hCov, hW.covariance_fun_eval,
      planeAncestorRight_covariance X.val X.property.2.1 hBot hTop, NNReal.coe_min]

/-- The conditional law of the actual ancestor labels on the coordinate
sigma-algebra. In particular this identifies countable height-window
events by the literal standard Wiener measure. -/
theorem planeAncestorLabels_coordinateLaw (X : PlaneSnakeHolderLifetime)
    (hBot : Tendsto X.val atBot atTop) (hTop : Tendsto X.val atTop atTop) :
    (planeSnakeLabelKernel X).map (fun (Z : C(ℝ, ℝ)) (h : ℝ≥0) => Z (planeAncestorRight X.val h)) =
      standardWienerPathLaw.toMeasure.map (fun (B : C(ℝ≥0, ℝ)) (h : ℝ≥0) => B h) := by
  let read (Z : C(ℝ, ℝ)) (h : ℝ≥0) : ℝ := Z (planeAncestorRight X.val h)
  let path (B : C(ℝ≥0, ℝ)) (h : ℝ≥0) : ℝ := B h
  let marginals (J : Finset ℝ≥0) := standardWienerPathLaw.toMeasure.map (fun B : C(ℝ≥0, ℝ) => J.restrict B)
  have hRead : Measurable read := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have hPath : Measurable path := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have hGaussian : IsProjectiveLimit ((planeSnakeLabelKernel X).map read) marginals := by
    intro J
    rw [Measure.map_map J.measurable_restrict hRead]
    exact (planeAncestorLabels_hasLaw_wiener X hBot hTop J).map_eq
  apply hGaussian.unique
  intro J
  rw [Measure.map_map J.measurable_restrict hPath]
  rfl

end WP.V5.Brownian.TangentCoding
