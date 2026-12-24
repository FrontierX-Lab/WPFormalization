import Papers.WP.Proof.Spectral.ActualGeneralFilledLocal.GlobalCauchy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeakArray
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledLocalH1 WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Complex notation for the SAME first-chart weak cotangent coding.
Its real and imaginary parts are the original NormalWeakH1 components;
this defines no new gradient, measure, weight or geometry. -/
def arrayComponent (D:ℕ→Plane→ℂ)(p:FilledPoint C.lift.group):ℂ:=
 let i:=chartIndex (actualAtlas C) p
 D i (Complex.measurableEquivRealProd (((actualAtlas C).chart i) p))/
   (Real.sqrt (pointWeight (actualWeight C) p):ℂ)

lemma arrayComponent_measurable (D:ℕ→Plane→ℂ)(hD:∀i,Measurable (D i)):
 Measurable (arrayComponent C D):=by
 classical
 let A:=actualAtlas C
 let w:=actualWeight C
 let coord:ℕ→FilledPoint C.lift.group→ℂ:=fun i=>((A.chart i).source).piecewise (A.chart i) (fun _=>0)
 let coeff:ℕ→ℂ→ℝ:=fun i=>((A.chart i).target).piecewise (w.weight i) (fun _=>1)
 have hc (i:ℕ):Measurable (coord i):=
   (A.chart i).continuousOn.measurable_piecewise continuousOn_const (A.chart i).open_source.measurableSet
 have hw (i:ℕ):Measurable (coeff i):=
   (w.continuous i).measurable_piecewise continuousOn_const (A.chart i).open_target.measurableSet
 let F:ℕ→FilledPoint C.lift.group→ℂ:=fun i p=>
   D i (Complex.measurableEquivRealProd (coord i p))/(Real.sqrt (coeff i (coord i p)):ℂ)
 have hF (i:ℕ):Measurable (F i):=
   ((hD i).comp (Complex.measurableEquivRealProd.measurable.comp (hc i))).div
     (Complex.measurable_ofReal.comp (((hw i).comp (hc i)).sqrt))
 let :∀i:ℕ,DecidablePred (A.chart i).source:=fun _=>Classical.decPred _
 have hm:=Measurable.find hF (fun i=>(A.chart i).open_source.measurableSet) A.cover
 convert hm using 1
 funext p
 have hp:=chartIndex_mem A p
 have hz:=((A.chart (chartIndex A p)).map_source hp)
 change arrayComponent C D p=F (chartIndex A p) p
 dsimp only [arrayComponent,F,coord,coeff,pointWeight]
 rw [Set.piecewise_eq_of_mem _ _ _ hp,Set.piecewise_eq_of_mem _ _ _ hz]

lemma chartIndex_eq_of_mem_cell (i:ℕ)(p:FilledPoint C.lift.group)
 (hp:p∈chartCell (actualAtlas C) i):chartIndex (actualAtlas C) p=i:=by
 by_contra h
 exact (Set.disjoint_left.mp (chartCell_pairwiseDisjoint (actualAtlas C) h)
   (point_mem_first_cell (actualAtlas C) p) hp)

lemma arrayComponent_inverse_cell (D:ℕ→Plane→ℂ)(i:ℕ)(z:ℂ)
 (hz:z∈coordinateCell (actualAtlas C) i):
 arrayComponent C D (((actualAtlas C).chart i).symm z)=
   D i (Complex.measurableEquivRealProd z)/(Real.sqrt ((actualWeight C).weight i z):ℂ):=by
 have ht:=coordinateCell_subset (actualAtlas C) i hz
 have hs:=((actualAtlas C).chart i).map_target ht
 have hp:=((coordinateCell_at (actualAtlas C) i _ hs).mp (by rwa [((actualAtlas C).chart i).right_inv ht]))
 have hi:=chartIndex_eq_of_mem_cell C i _ hp
 dsimp only [arrayComponent,pointWeight]
 rw [hi,((actualAtlas C).chart i).right_inv ht]

lemma arrayComponent_sub (D E:ℕ→Plane→ℂ):
 arrayComponent C (D-E)=arrayComponent C D-arrayComponent C E:=by
 funext p
 exact sub_div _ _ _

end WP.V5.Spectral.FilledWeakArray
