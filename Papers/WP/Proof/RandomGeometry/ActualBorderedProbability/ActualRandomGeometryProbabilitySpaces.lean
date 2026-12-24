import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPProbability
import Papers.WP.Proof.Local.AreaRootedBalls.SurfaceLaw
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.Targets.MeasuredQuotients
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NormalizedFiniteSnake
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerEscape
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneLocalLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Attachment
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical
import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath

/-! The physical probability spaces for the original WP curve, local and Brownian branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Stage1.NativeQuotient
open WP.V5.MeasuredGeometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.InfiniteAreaClassLaw WP.V5.Brownian.BC.RootSourceAttachment
open WP.Probability.Wiener WP.Probability.SpineClassicalProposal

/-- The normalized physical WP measure on the canonical original all-cusp moduli space. -/
def actualCofiniteWPProbability (g n : ℕ) :
    Measure (actualWPModuli g n (fun _ => 0)) :=
  let μ := actualWPModuliMeasure g n (fun _ => 0)
  (μ univ)⁻¹ • μ

theorem actualCofiniteWPProbability_isProbability (g n : ℕ) (st : Stable g n) :
    IsProbabilityMeasure (actualCofiniteWPProbability g n) := by
  let L : Fin n → ℝ := fun _ => 0
  have hL (i : Fin n) : 0 ≤ L i := le_rfl
  have hPos := actual_wp_moduli_measure_pos g n L st hL
  have hFinite := actualWPModuliMeasure_finite g n L st hL
  constructor
  rw [actualCofiniteWPProbability, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hPos.ne' hFinite

/-- The cofinite group of the same source as the actual ordered labelled cuts. -/
def actualWPCofiniteGroup (g n : ℕ)
    (x : actualWPModuli g n (fun _ => 0)) : CofiniteSurfaceGroup :=
  let D := actualWPCofiniteCurveData g n
  ⟨sourceGroup (D.model x).surface (D.regularity x), D.cofinite x⟩

theorem measurable_actualWPCofiniteGroup (g n : ℕ) :
    Measurable (actualWPCofiniteGroup g n) :=
  (actualWPCofiniteCurveData g n).measurableGroup.subtype_mk.subtype_mk

/-- Original normalized WP followed by the physical area and angle root of
that same marked quotient. -/
def actualWPFrameLaw (g n : ℕ) : Measure SurfaceGroup :=
  (actualCofiniteWPProbability g n).bind (fun x => surfaceFrameLaw (actualWPCofiniteGroup g n x))

theorem actualWPFrameLaw_isProbability (g n : ℕ) (st : Stable g n) :
    IsProbabilityMeasure (actualWPFrameLaw g n) := by
  let μ := actualCofiniteWPProbability g n
  let _ : IsProbabilityMeasure μ := actualCofiniteWPProbability_isProbability g n st
  let K (x : actualWPModuli g n (fun _ => 0)) : Measure SurfaceGroup :=
    surfaceFrameLaw (actualWPCofiniteGroup g n x)
  have hK : Measurable K :=
    measurable_surfaceFrameLaw.comp (measurable_actualWPCofiniteGroup g n)
  constructor
  change (μ.bind K) univ = 1
  rw [Measure.bind_apply (m := μ) (f := K) MeasurableSet.univ hK.aemeasurable]
  have hMass (x : actualWPModuli g n (fun _ => 0)) : K x univ = 1 := measure_univ
  simp only [hMass, lintegral_const, measure_univ, mul_one]

/-- The local-geometry law on complete pointed hyperbolic isometry classes. -/
def actualWPHyperbolicLaw (g n : ℕ) (st : Stable g n) :
    ProbabilityMeasure (HyperbolicClass quotientClassicalGeometry) :=
  ⟨(actualWPFrameLaw g n).map (hyperbolicQuotientClass quotientClassicalGeometry),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_hyperbolicQuotientClass quotientClassicalGeometry).aemeasurable).mpr
      (actualWPFrameLaw_isProbability g n st)⟩

/-- The ball readout keeps the closed ambient ball, its physical root,
and its unnormalized restricted area. -/
theorem actualWP_ballLaw_eq_frameMap (g n : ℕ) (st : Stable g n) (r : ℝ≥0) :
    ballLaw quotientClassicalGeometry (actualWPHyperbolicLaw g n st).toMeasure r =
      (actualWPFrameLaw g n).map (fun Γ => quotientBall quotientClassicalGeometry Γ r) := by
  change ((actualWPFrameLaw g n).map (hyperbolicQuotientClass quotientClassicalGeometry)).map
    (fun x => hyperbolicBall quotientClassicalGeometry x r) = _
  rw [Measure.map_map (measurable_hyperbolicBall quotientClassicalGeometry r)
    (measurable_hyperbolicQuotientClass quotientClassicalGeometry)]
  congr 1
  funext Γ
  exact WP.V5.Local.QuotientClassBorel.measuredBall_quotientClass quotientClassicalGeometry Γ r

/-- The natural volume and original root of the normalized finite snake. -/
def actualBrownianSphereProbability : ProbabilityMeasure CompactGHP :=
  normalizedFiniteSnakeLaw.map (fun w => measuredUnitSphereAt w 0)

set_option maxHeartbeats 800000 in
-- Resolving the Borel product readout reached the default 200,000 heartbeats.
theorem measurable_actualBrownianSphereReadout :
    Measurable (fun w : LifetimeLabelPaths => measuredUnitSphereAt w 0) := by
  let atZero (w : LifetimeLabelPaths) : LifetimeLabelPaths × I := (w, 0)
  have hTime : Measurable (fun _ : LifetimeLabelPaths => (0 : I)) := measurable_const
  have hZero : Measurable atZero :=
    (measurable_id : Measurable (id : LifetimeLabelPaths → LifetimeLabelPaths)).prodMk hTime
  change Measurable ((fun p : LifetimeLabelPaths × I => measuredUnitSphereAt p.1 p.2) ∘ atZero)
  exact measurable_measuredUnitSphereAt.comp hZero

/-- The proper-path law with the original radial Wiener lifetimes and
conditional Gaussian labels. -/
def actualBrownianPlanePaths : ProbabilityMeasure NonnegativeProperPlanePaths :=
  actual_originalPlaneSnakeProperLaw.choose

theorem actualBrownianPlanePaths_marginal :
    actualBrownianPlanePaths.toMeasure.map (fun p => p.val.val) =
      (planeSnakeLifetimeLabelLaw
        (originalPlaneTransientLifetimeLaw actual_radialWiener_escapes)).toMeasure.map
          (fun p => (p.1.val.val, p.2)) :=
  actual_originalPlaneSnakeProperLaw.choose_spec

/-- The measured proper Brownian plane with the coding's natural volume. -/
def actualBrownianPlaneProbability : ProbabilityMeasure ProperGHP :=
  actualBrownianPlanePaths.map (fun p => toProperGHP (labelledPlane p.val))

/-- The complete original infinite WP surfaces on the canonical spine and
its actual physical area-rooted decoration. -/
def actualInfiniteWPRealizations : SupportedRealizations :=
  Classical.choice supportedRealizations_nonempty

theorem actualInfiniteWPClassLaw_source :
    let S := canonicalSpineSource halfType
    IsProbabilityMeasure (infiniteClassLaw actualInfiniteWPRealizations S) ∧
      (infiniteCompleteDecorationLaw.prod S.probability).bind
        (completeClassKernel actualInfiniteWPRealizations) =
        infiniteClassLaw actualInfiniteWPRealizations S := by
  obtain ⟨spineScale, _, h⟩ := actual_source_infinite_class_law
  let wienerMeasure := standardWienerPathLaw.toMeasure
  let coordinate (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure wienerMeasure := inferInstance
  have hBrownian : IsBrownianReal coordinate wienerMeasure :=
    coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath wienerMeasure coordinate hBrownian spineScale
  exact h quotientClassicalGeometry actualInfiniteWPRealizations (canonicalSpineSource halfType)
    (C(ℝ≥0, ℝ)) wienerMeasure coordinate hBrownian Z hZ hPath

/-- The actual source data for curve counts, marked cuts, and local and Brownian readouts. -/
structure ActualRandomGeometryProbabilitySpaces where
  curves (g n : ℕ) : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n
  curves_eq (g n : ℕ) : curves g n = actualWPCofiniteCurveData g n
  wp (g n : ℕ) : Measure (actualWPModuli g n (fun _ => 0))
  wp_eq (g n : ℕ) : wp g n = actualCofiniteWPProbability g n
  localLaw (g n : ℕ) (st : Stable g n) :
    ProbabilityMeasure (HyperbolicClass quotientClassicalGeometry)
  localLaw_eq (g n : ℕ) (st : Stable g n) : localLaw g n st = actualWPHyperbolicLaw g n st
  sphere : ProbabilityMeasure CompactGHP
  sphere_eq : sphere = actualBrownianSphereProbability
  plane : ProbabilityMeasure ProperGHP
  plane_eq : plane = actualBrownianPlaneProbability
  infiniteWP : ProbabilityMeasure ProperGHP
  infiniteWP_eq : infiniteWP.toMeasure =
    infiniteClassLaw actualInfiniteWPRealizations (canonicalSpineSource halfType)

/-- The original physical curves and labelled cuts, the common WP-rooted
local state, and the original finite and infinite Brownian carriers. -/
def actualRandomGeometryProbabilitySpaces : ActualRandomGeometryProbabilitySpaces where
  curves := actualWPCofiniteCurveData
  curves_eq _ _ := rfl
  wp := actualCofiniteWPProbability
  wp_eq _ _ := rfl
  localLaw := actualWPHyperbolicLaw
  localLaw_eq _ _ _ := rfl
  sphere := actualBrownianSphereProbability
  sphere_eq := rfl
  plane := actualBrownianPlaneProbability
  plane_eq := rfl
  infiniteWP := ⟨_, actualInfiniteWPClassLaw_source.1⟩
  infiniteWP_eq := rfl

end WP.V5.GenuineChildCut
