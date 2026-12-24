import Papers.WP.Proof.Spectral.ActualGeneralFilledNormalH1.Data

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.GeneralNormalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledWeakArray WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1
open WP.V5.Spectral.GeneralCuspNorm WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group):=WP.V5.Spectral.SourceCuspFilling.normal_source_filling_compact C

/-- ONE actual same-carrier metric and normal geometry BEFORE ALL original
weak H1 functions. The original atlas, weight, full modified area and path
metric are identified explicitly. General H1 membership, EXACT energy
and9/8 are proved outputs; there is no caller density or extension field.
The public TYPE contains no classical chosen metric construction DATA. -/
theorem exists_actual_normal_general_weak_H1_extension (root:FilledPoint C.lift.group):
 ∃(m:MetricSpace (FilledPoint C.lift.group))
   (hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)))
   (hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace)
   (G:SmoothRealization (pointedFromMetric C m hm hp root)),
   HEq G.charts (inferInstance:ChartedSpace ℂ (FilledPoint C.lift.group)) ∧
   HEq G.atlas (actualAtlas C) ∧HEq G.weight (actualWeight C) ∧
   (pointedFromMetric C m hm hp root).measure=filledModifiedMeasure C ∧
   (∀q r:FilledPoint C.lift.group,
     ENNReal.ofReal (@dist _ m.toDist q r)=intrinsicEDist (actualWeight C) q r) ∧
   ∀(_hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (_hf:MemLp f 2 (OrbitSurface.area C.lift.group))
    (gx gy:Plane→ℂ),IsWeakGradient C.lift.group f gx gy→ gradientEnergy C.lift.group gx gy<⊤→
    ∃DX DY:ℕ→Plane→ℂ,
     HasWeakH1Gradient (pointedFromMetric C m hm hp root) G.toConformalRealization
       (fun p=>(extendFunction C f p).re) (fun i z=>(DX i z).re) (fun i z=>(DY i z).re) ∧
     HasWeakH1Gradient (pointedFromMetric C m hm hp root) G.toConformalRealization
       (fun p=>(extendFunction C f p).im) (fun i z=>(DX i z).im) (fun i z=>(DY i z).im) ∧
     (∫⁻p,ENNReal.ofReal (‖arrayComponent C DX p‖^2+‖arrayComponent C DY p‖^2)
       ∂filledModifiedMeasure C)=gradientEnergy C.lift.group gx gy ∧
     (∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)≤
       9*(∫⁻p,ENNReal.ofReal (‖extendFunction C f p‖^2) ∂filledModifiedMeasure C)+
       8*gradientEnergy C.lift.group gx gy:=by
 let h:=WP.V5.Geometry.ConformalNormal.MetricConstruction.Classical.smooth_compact_metric_dictionary
 let m:=weightedMetric h (FilledPoint C.lift.group) (actualAtlas C) (actualWeight C) (actualWeight_smooth C)
 have hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)):=rfl
 have hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace:=weightedMetric_proper h _ _ _ _
 refine ⟨m,hm,hp,actualGeometry C h root,HEq.rfl,HEq.rfl,HEq.rfl,?_,?_,?_⟩
 · exact actual_weight_area_eq_modified_measure C
 · exact (actualGeometry C h root).metric_eq
 · intro hG f hf gx gy hw hE
   obtain ⟨DX,DY,_hmx,_hmy,hM,hX,hY,hLocal,hEnergy,hNorm⟩:=
     actual_original_weak_H1_extension C hG f hf gx gy hw hE
   exact ⟨DX,DY,real_normal_h1_of_array_data C root f DX DY hM hX hY hLocal,
     imag_normal_h1_of_array_data C root f DX DY hM hX hY hLocal,hEnergy,hNorm⟩

end WP.V5.Spectral.GeneralNormalH1
