import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Area
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.Global
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.ActualFilledNormal
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.VolumeInjectivity
open Set Metric MeasureTheory Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Uniform actual computed injectivity on the remaining thick branch.
Its domain consists only of true original point classifications and deck
moves; the actual new ball-area estimate is proved internally. -/
theorem actual_thick_uniform_injectivity (d : ℝ) (hd : 0<d) :
    ∃eps : ℝ, 0<eps ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        ∀x : ℍ,
          (∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
            range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive)) →
          (∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
            OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c) →
          (∀gamma : C.lift.group, gamma≠1 → d≤dist x ((gamma:SL(2,ℝ)) • x)) →
          ENNReal.ofReal eps < injectivityRadius (actualWeight C)
            (oldPoint C.lift.group (OrbitSurface.projection C.lift.group x)) := by
  obtain ⟨K,hK,hcurv⟩ := actual_filled_gaussian_curvature_uniform
  let a := min (1/4:ℝ) (min (protectionRadius/8) (min (d/32) (Real.pi/(64*Real.sqrt K))))
  have ha : 0<a := lt_min (by norm_num) (lt_min (by positivity [protectionRadius_positive])
    (lt_min (by positivity) (by positivity [Real.pi_pos])))
  have haq : a≤1/4 := min_le_left _ _
  have haP : a≤protectionRadius/8 := (min_le_right _ _).trans (min_le_left _ _)
  have haD : a≤d/32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haK : a≤Real.pi/(64*Real.sqrt K) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprotect : 2*a<protectionRadius := by nlinarith [protectionRadius_positive]
  have hsmall : 2*a<d/8 := by nlinarith
  let r := 2*a
  let v := Real.pi*a^2/4
  have hr : 0<r := by positivity
  have hv : 0<v := by positivity [Real.pi_pos]
  have hCGT : 8*r*Real.sqrt K<Real.pi := by
    have hden : 0<64*Real.sqrt K := by positivity
    have hle := (le_div_iff₀ hden).mp haK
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
  intro x hC hL hmove
  let p := oldPoint C.lift.group (OrbitSurface.projection C.lift.group x)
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
    exact actual_thick_intrinsic_ball_area C d hd x a ha haq hprotect hsmall hC hL hmove
  have hi := VolumeInjectivity.Classical.compact_volume_injectivity_comparison
    K r v hK hr hv hCGT X G hcomp hconn hcurveq p hvol
  apply lt_of_lt_of_le ?_ hi
  exact (ENNReal.ofReal_lt_ofReal_iff hce).mpr (by dsimp only [e];linarith)
end WP.V5.Spectral.UniformInjectivity
