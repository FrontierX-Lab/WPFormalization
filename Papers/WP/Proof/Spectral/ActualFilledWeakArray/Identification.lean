import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Cells

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeakArray
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.ChartDerivativeCauchy
open WP.V5.Spectral.GeneralFilledLocal WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma smooth_array_measurable (f:ActualPDE.Surface C.lift.group→ℂ)(d:ℂ)(i:ℕ):
 Measurable (fun p:Plane=>derivativeField C f i d (Complex.measurableEquivRealProd.symm p)):=
 (measurable_fderiv_apply_const ℝ _ d).comp Complex.measurableEquivRealProd.symm.measurable

lemma smooth_array_component (f:ActualPDE.Surface C.lift.group→ℂ)(d:ℂ):
 arrayComponent C (fun i p=>derivativeField C f i d (Complex.measurableEquivRealProd.symm p))=
 filledComponent C (extendFunction C f) d:=by
 funext p
 dsimp only [arrayComponent,derivativeField,filledComponent]
 rw [Complex.measurableEquivRealProd.symm_apply_apply]

/-- The SAME local weak derivative array and the SAME global normalized
L2 limit are identified on every first-chart cell, then on the whole
actual filled surface. This is a proof, not a compatibility field. -/
theorem identify_global_gradient_limit
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)(d:ℂ)
 (D:ℕ→Plane→ℂ)(hD:∀i,Measurable (D i))
 (hLocal:∀i,Tendsto (fun j=>eLpNorm
   ((fun p:Plane=>derivativeField C (F j) i d (Complex.measurableEquivRealProd.symm p))-D i)
   2 ((volume:Measure Plane).restrict (preferredDomain C (chartBase C i)))) atTop (nhds 0))
 (V:FilledPoint C.lift.group→ℂ)(hV:MemLp V 2 (filledModifiedMeasure C))
 (hGlobal:Tendsto (fun j=>eLpNorm (filledComponent C (extendFunction C (F j)) d-V)
   2 (filledModifiedMeasure C)) atTop (nhds 0)):
 arrayComponent C D=ᵐ[filledModifiedMeasure C]V ∧
 MemLp (arrayComponent C D) 2 (filledModifiedMeasure C):=by
 let A:=actualAtlas C
 have hCell (i:ℕ):arrayComponent C D=ᵐ[(filledModifiedMeasure C).restrict (chartCell A i)]V:=by
   have ht:=arrayComponent_cell_L2_tendsto C
     (fun j i p=>derivativeField C (F j) i d (Complex.measurableEquivRealProd.symm p)) D
     (fun j i=>smooth_array_measurable C (F j) d i) hD i (hLocal i)
   simp_rw [smooth_array_component] at ht
   have hv:Tendsto (fun j=>eLpNorm (filledComponent C (extendFunction C (F j)) d-V)
     2 ((filledModifiedMeasure C).restrict (chartCell A i))) atTop (nhds 0):=by
     apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGlobal
     · exact Eventually.of_forall fun _=>bot_le
     · exact Eventually.of_forall fun j=>eLpNorm_mono_measure _ Measure.restrict_le_self
   exact raw_L2_limit_unique _ _ _ _ ht hv
 have hcover:(⋃i:ℕ,chartCell A i)=univ:=by
   apply eq_univ_of_forall
   intro p
   exact mem_iUnion.mpr ⟨chartIndex A p,point_mem_first_cell A p⟩
 have he:arrayComponent C D=ᵐ[filledModifiedMeasure C]V:=by
   have h:∀ᵐp ∂(filledModifiedMeasure C).restrict (⋃i:ℕ,chartCell A i),arrayComponent C D p=V p:=
     (ae_restrict_iUnion_iff (fun i:ℕ=>chartCell A i) (fun p=>arrayComponent C D p=V p)).mpr hCell
   rwa [hcover,Measure.restrict_univ] at h
 exact ⟨he,hV.ae_eq he.symm⟩

end WP.V5.Spectral.FilledWeakArray
