import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.CuspNoncollapse
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.Global
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Spectral.ActualFilledNormal WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.VolumeInjectivity
open WP.V5.MeasuredGeometry Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The actual computed exponential-map injectivity radius is uniformly
positive on the WHOLE original closed cusp tails and their added centers.
The constant precedes ALL actual sources/cusps/points. The source ball
bound is supplied by OWN paths and area, not by a new field or premise. -/
theorem actual_whole_cusp_uniform_injectivity (d : ℝ) (hd : 0<d) (hdfill : d<fillCut) :
    ∃eps : ℝ, 0<eps ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        ∀(c : ParabolicCuspClass C.lift.group)(p : FilledPoint C.lift.group),
          p∈oldPoint C.lift.group '' closure (cuspClassRegionAt C.lift.group d c) ∪
            {newPoint C.lift.group c} →
          ENNReal.ofReal eps < injectivityRadius (actualWeight C) p := by
  obtain ⟨K,hK,hcurv⟩ := actual_filled_gaussian_curvature_uniform
  obtain ⟨m,M,eta,hm,hM,heta,harea⟩ := whole_cusp_all_small_scales d hd hdfill
  let s := min eta (Real.pi/(16*Real.sqrt K*Real.sqrt M))
  have hden : 0<16*Real.sqrt K*Real.sqrt M := by positivity
  have hs : 0<s := lt_min heta (div_pos Real.pi_pos hden)
  have hse : s≤eta := min_le_left _ _
  let r := Real.sqrt M*s
  let v := m*(s^2*Real.pi)
  have hr : 0<r := mul_pos (Real.sqrt_pos.mpr hM) hs
  have hv : 0<v := mul_pos hm (mul_pos (sq_pos_of_pos hs) Real.pi_pos)
  have hsmall : 8*r*Real.sqrt K<Real.pi := by
    have hle := (le_div_iff₀ hden).mp (show s≤Real.pi/(16*Real.sqrt K*Real.sqrt M) from min_le_right _ _)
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
  intro c p hp
  let X := sourcePointed C p
  let G := sourceGeometry C p
  let : MetricSpace X := X.metric
  have hcomp : CompactSpace X := inferInstance
  have hconn : ConnectedSpace X := inferInstance
  have hcurveq : (letI := G.charts; ∀q : X, |gaussianCurvature G.weight q|≤K) :=
    hcurv Gamma n C
  have hball : @Metric.ball X X.metric.toPseudoMetricSpace p r =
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
    exact harea s hs hse Gamma n C c p hp
  have hi := VolumeInjectivity.Classical.compact_volume_injectivity_comparison
    K r v hK hr hv hsmall X G hcomp hconn hcurveq p hvol
  apply lt_of_lt_of_le ?_ hi
  exact (ENNReal.ofReal_lt_ofReal_iff hce).mpr (by dsimp only [e];linarith)
end WP.V5.Spectral.UniformInjectivity
