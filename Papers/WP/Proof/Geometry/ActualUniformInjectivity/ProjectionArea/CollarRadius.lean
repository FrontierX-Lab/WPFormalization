import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.CollarNoncollapse
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.Global
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Spectral.ActualFilledNormal WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.VolumeInjectivity WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open WP.V5.MeasuredGeometry Set Metric MeasureTheory Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- ONE positive computed injectivity bound BEFORE ALL original sources,
short classes and points of their ENTIRE original four-b collar cores.
Original actual paths/whole-window injection/Jacobian supply the required
ball volume internally, with no noncollapse or injectivity input field. -/
theorem actual_whole_collar_uniform_injectivity : ∃eps : ℝ, 0<eps ∧
    ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
        ∀q : OrbitSurface C.lift.group, q∈fourBuffer C.lift.group c →
          ENNReal.ofReal eps < injectivityRadius (actualWeight C) (oldPoint C.lift.group q) := by
  obtain ⟨K,hK,hcurv⟩ := actual_filled_gaussian_curvature_uniform
  let s := min (collarWindowRadius collarB) (Real.pi/(96*collarB*Real.sqrt K))
  have hden : 0<96*collarB*Real.sqrt K := by positivity [collarB_positive]
  have hs : 0<s := lt_min (collarWindowRadius_positive collarB collarB_positive) (div_pos Real.pi_pos hden)
  have hsR : s≤collarWindowRadius collarB := min_le_left _ _
  let r := 6*collarB*s
  let v := (2*collarB)^2*(s^2*Real.pi)
  have hr : 0<r := by positivity [collarB_positive]
  have hv : 0<v := by positivity [collarB_positive]
  have hsmall : 8*r*Real.sqrt K<Real.pi := by
    have hle := (le_div_iff₀ hden).mp (show s≤Real.pi/(96*collarB*Real.sqrt K) from min_le_right _ _)
    dsimp only [r]
    nlinarith [Real.pi_pos]
  let e := cgtRadiusBound K r v/2
  have hce := cgtRadiusBound_positive K r v hK hr hv
  refine ⟨e,half_pos hce,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  let : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C
  intro c hc q hq
  obtain ⟨⟨u,theta⟩,hu,rfl⟩ := hq
  let p := oldPoint C.lift.group (actualFermiMap C.lift.group
    (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
    (translationLength (classDeck C.lift.group c)) (u,theta))
  let X := sourcePointed C p
  let G := sourceGeometry C p
  let : MetricSpace X := X.metric
  have hcomp : CompactSpace X := inferInstance
  have hconn : ConnectedSpace X := inferInstance
  have hcurveq : (letI := G.charts; ∀q : X, |gaussianCurvature G.weight q|≤K) := hcurv Gamma n C
  have hball : @Metric.ball X X.metric.toPseudoMetricSpace p r=
      {q | intrinsicEDist (actualWeight C) p q<ENNReal.ofReal r} := by
    ext q
    change @dist _ X.metric.toDist q p<r ↔ _
    rw [dist_comm]
    have he : ENNReal.ofReal (dist p q)=intrinsicEDist (actualWeight C) p q := G.metric_eq p q
    change dist p q<r ↔ intrinsicEDist (actualWeight C) p q<ENNReal.ofReal r
    rw [←he]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).symm
  have hvol : ENNReal.ofReal v≤X.measure (@Metric.ball X X.metric.toPseudoMetricSpace p r) := by
    rw [hball]
    exact actual_collar_intrinsic_ball_area C c hc u theta hu s hs hsR
  have hi := VolumeInjectivity.Classical.compact_volume_injectivity_comparison
    K r v hK hr hv hsmall X G hcomp hconn hcurveq p hvol
  apply lt_of_lt_of_le ?_ hi
  exact (ENNReal.ofReal_lt_ofReal_iff hce).mpr (by dsimp only [e];linarith)
end WP.V5.Spectral.UniformInjectivity
