import Papers.WP.Proof.Geometry.ActualFilledLinearH1.H1

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLinearH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledLocalH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1 WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar.ClassicalTargets Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group) := WP.V5.Spectral.SourceCuspFilling.normal_source_filling_compact C

/-- ONE actual geometry before ALL source spaces; genuinely LINEAR
weak-derivative maps before ALL functions/mass/energy proofs. Their weak
IBP, local/global L2 and same modified area are proved, not input fields. -/
theorem exists_actual_linear_h1_transport (root:FilledPoint C.lift.group) :
    ∃(m:MetricSpace (FilledPoint C.lift.group))
      (hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)))
      (hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace)
      (G:SmoothRealization (pointedFromMetric C m hm hp root)),
      HEq G.charts (inferInstance:ChartedSpace ℂ (FilledPoint C.lift.group)) ∧
      HEq G.atlas (actualAtlas C) ∧ HEq G.weight (actualWeight C) ∧
      (pointedFromMetric C m hm hp root).measure=WP.V5.Spectral.ModifiedArea.filledModifiedMeasure C ∧
      ∀(T:Submodule ℝ (OrbitSurface C.lift.group→ℂ))
        (_hT:∀f:T,ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f.val) UpperHalfPlane.upperHalfPlaneSet),
        ∃Dx Dy:T→ₗ[ℝ](ℕ→Plane→ℝ),∀f:T,
          MemLp f.val 2 (OrbitSurface.area C.lift.group) →
          (∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f.val (_hT f) q)
            ∂OrbitSurface.area C.lift.group)<⊤ →
          HasWeakH1Gradient (pointedFromMetric C m hm hp root) G.toConformalRealization
            (fun p=>(extendFunction C f.val p).re) (Dx f) (Dy f) := by
  let h:=Classical.smooth_compact_metric_dictionary
  let m:=weightedMetric h (FilledPoint C.lift.group) (actualAtlas C) (actualWeight C) (actualWeight_smooth C)
  have hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)):=rfl
  have hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace:=weightedMetric_proper h _ _ _ _
  refine ⟨m,hm,hp,actualGeometry C h root,HEq.rfl,HEq.rfl,HEq.rfl,
    actual_weight_area_eq_modified_measure C,?_⟩
  intro T hT
  refine ⟨derivativeMap C T hT (1,0),derivativeMap C T hT (0,1),?_⟩
  intro f hL2 hE
  exact masked_normal_h1 C root f.val (hT f) hL2 hE
end WP.V5.Spectral.FilledLinearH1
