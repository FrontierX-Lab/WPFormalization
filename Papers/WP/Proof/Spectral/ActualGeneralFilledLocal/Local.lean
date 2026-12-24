import Papers.WP.Proof.Spectral.ActualGeneralFilledLocal.Inputs
import Papers.WP.Proof.Geometry.ActualFilledLocalH1.Whole

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.GeneralFilledLocal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ChartFunctionControl
open WP.V5.Spectral.ChartDerivativeCauchy WP.V5.Spectral.FilledLocalH1
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- EVERY original finite-energy L2 function has genuine distributional
weak derivatives on every full preferred filled chart. The derivatives
are limits, not Frechet derivatives of a possibly nonsmooth representative. -/
theorem local_h1_of_actual_form_approximation
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (a:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (ha:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (a j))
 (hEa:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((ha j).2.toLp (a j))<⊤)
 (hMass:Tendsto (fun j=>(ha j).2.toLp (a j)) atTop (nhds (hf.toLp f)))
 (hErr:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
    (hf.toLp f-(ha j).2.toLp (a j))) atTop (nhds 0))
 (i:ℕ):
 let U:=preferredDomain C (chartBase C i)
 let F:=preferredFunction C (chartBase C i) f
 ∃gx gy:Plane→ℂ,
  Measurable gx ∧Measurable gy ∧MemLp gx 2 (volume.restrict U) ∧MemLp gy 2 (volume.restrict U) ∧
  (∀K:Set Plane,IsCompact K→K⊆U→
   MemLp F 2 (volume.restrict K) ∧
   MemLp gx 2 (volume.restrict K) ∧MemLp gy 2 (volume.restrict K)) ∧
  WeakGradientOn U F gx gy ∧
  Tendsto (fun j=>eLpNorm ((fun p:Plane=>derivativeField C (a j) i 1
    (Complex.measurableEquivRealProd.symm p))-gx) 2 (volume.restrict U)) atTop (nhds 0) ∧
  Tendsto (fun j=>eLpNorm ((fun p:Plane=>derivativeField C (a j) i Complex.I
    (Complex.measurableEquivRealProd.symm p))-gy) 2 (volume.restrict U)) atTop (nhds 0):=by
 obtain ⟨gx,hgxm,hgx,htx⟩:=actual_plane_derivative_limit C hG a ha hEa (hf.toLp f) hErr i 1 (Or.inl rfl)
 obtain ⟨gy,hgym,hgy,hty⟩:=actual_plane_derivative_limit C hG a ha hEa (hf.toLp f) hErr i Complex.I (Or.inr rfl)
 let U:=preferredDomain C (chartBase C i)
 let F:=preferredFunction C (chartBase C i) f
 let A:ℕ→Plane→ℂ:=fun j=>preferredFunction C (chartBase C i) (a j)
 let DX:ℕ→Plane→ℂ:=fun j p=>derivativeField C (a j) i 1 (Complex.measurableEquivRealProd.symm p)
 let DY:ℕ→Plane→ℂ:=fun j p=>derivativeField C (a j) i Complex.I (Complex.measurableEquivRealProd.symm p)
 have hFilled:=original_to_filled_raw_L2_tendsto C a f (fun j=>(ha j).2) hf hMass
 have hfm:=original_filled_memLp_modified C f hf
 have ham (j:ℕ):=original_filled_memLp_modified C (a j) (ha j).2
 have hdx (j:ℕ):MemLp (DX j) 2 (volume.restrict U):=
   complex_plane_preimage_memLp _ ((actualAtlas C).chart i).open_target.measurableSet _
     (derivativeField_memLp C hG (a j) (ha j) (hEa j) i 1 (Or.inl rfl))
 have hdy (j:ℕ):MemLp (DY j) 2 (volume.restrict U):=
   complex_plane_preimage_memLp _ ((actualAtlas C).chart i).open_target.measurableSet _
     (derivativeField_memLp C hG (a j) (ha j) (hEa j) i Complex.I (Or.inr rfl))
 have hlim:∀K:Set Plane,IsCompact K→K⊆U→
   MemLp F 2 (volume.restrict K) ∧MemLp gx 2 (volume.restrict K) ∧MemLp gy 2 (volume.restrict K):=by
   intro K hK hKU
   exact ⟨plane_compact_chart_function_memLp C i K hK hKU _ hfm,
     hgx.mono_measure (Measure.restrict_mono_set volume hKU),
     hgy.mono_measure (Measure.restrict_mono_set volume hKU)⟩
 refine ⟨gx,gy,hgxm,hgym,hgx,hgy,hlim,?_,htx,hty⟩
 apply WeakL2Closed.weakGradientOn_of_local_L2_limit U (preferredDomain_open C _) A DX DY F gx gy
 · intro j
   have ho:(∫⁻q,ENNReal.ofReal (WP.V5.Stage1.FermiCollar.complexSurfaceGradientDensity
       C.lift.group (a j) ((ha j).1.of_le (by simp)) q) ∂OrbitSurface.area C.lift.group)<⊤:=by
     rw [←WP.V5.Stage1.FermiCollar.actual_smooth_closed_energy_eq_surface_integral C.lift.group hG (a j) (ha j)]
     exact hEa j
   have hw:=(actual_preferred_chart_local_h1 C (chartBase C i) (a j)
     ((ha j).1.of_le (by simp)) (ha j).2 ho).2.2.2
   have hx:(fun p:Plane=>fderiv ℝ (A j) p (1,0))=DX j:=by
     funext p
     exact preferred_actual_derivative C (chartBase C i) (a j) p (1,0)
   have hy:(fun p:Plane=>fderiv ℝ (A j) p (0,1))=DY j:=by
     funext p
     exact preferred_actual_derivative C (chartBase C i) (a j) p (0,1)
   change WeakGradientOn U (A j) _ _ at hw
   rw [hx,hy] at hw
   exact hw
 · intro K hK hKU j
   exact ⟨plane_compact_chart_function_memLp C i K hK hKU _ (ham j),
     (hdx j).mono_measure (Measure.restrict_mono_set volume hKU),
     (hdy j).mono_measure (Measure.restrict_mono_set volume hKU)⟩
 · exact hlim
 · intro K hK hKU
   exact ⟨plane_compact_chart_function_L2_tendsto C i K hK hKU _ _ ham hfm hFilled,
     restrict_eLpNorm_tendsto_zero volume K U hKU DX gx htx,
     restrict_eLpNorm_tendsto_zero volume K U hKU DY gy hty⟩

/-- The local H1 data for ANY original finite-energy L2 representative.
The same actual compact approximation is constructed internally. -/
theorem actual_general_preferred_chart_local_h1
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (hE:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)<⊤)
 (i:ℕ):
 let U:=preferredDomain C (chartBase C i)
 let F:=preferredFunction C (chartBase C i) f
 ∃gx gy:Plane→ℂ,
  (∀K:Set Plane,IsCompact K→K⊆U→
   MemLp F 2 (volume.restrict K) ∧
   MemLp gx 2 (volume.restrict K) ∧MemLp gy 2 (volume.restrict K)) ∧
  WeakGradientOn U F gx gy:=by
 obtain ⟨a,ha,_hc,hEa,hMass,hErr,_hEnergy⟩:=
   GeneralCuspNorm.actual_original_finite_energy_compact_approximation
     C.lift.group hG (hf.toLp f) hE
 obtain ⟨gx,gy,_mx,_my,_hx,_hy,hK,hW,_hcx,_hcy⟩:=
   local_h1_of_actual_form_approximation C hG f hf a ha hEa hMass hErr i
 exact ⟨gx,gy,hK,hW⟩

end WP.V5.Spectral.GeneralFilledLocal
