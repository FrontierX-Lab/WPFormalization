import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Energy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeakArray
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledGradient
open WP.V5.Spectral.GeneralFilledLocal WP.V5.Spectral.GeneralCuspNorm
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The full general finite-energy extension, on the SOLE original
filled atlas/weight/measure. All local and global weak H1 data and EXACT
energy conservation are outputs proved from the actual original form.
The extension remains the same raw f at old points and 0 at centers. -/
theorem actual_general_filled_weak_H1_energy
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (hE:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)<⊤):
 ∃DX DY:ℕ→Plane→ℂ,
  (∀i,Measurable (DX i)) ∧(∀i,Measurable (DY i)) ∧
  MemLp (extendFunction C f) 2 (filledModifiedMeasure C) ∧
  MemLp (arrayComponent C DX) 2 (filledModifiedMeasure C) ∧
  MemLp (arrayComponent C DY) 2 (filledModifiedMeasure C) ∧
  (∀i:ℕ,
   let U:=preferredDomain C (chartBase C i)
   let F:=preferredFunction C (chartBase C i) f
   (∀K:Set Plane,IsCompact K→K⊆U→
     MemLp F 2 (volume.restrict K) ∧MemLp (DX i) 2 (volume.restrict K) ∧
       MemLp (DY i) 2 (volume.restrict K)) ∧
   WeakGradientOn U F (DX i) (DY i)) ∧
  (∫⁻p,ENNReal.ofReal (‖arrayComponent C DX p‖^2+‖arrayComponent C DY p‖^2)
    ∂filledModifiedMeasure C)=
    WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f):=by
 obtain ⟨a,ha,_hc,hEa,hMass,hErr,hValue⟩:=
   actual_original_finite_energy_compact_approximation C.lift.group hG (hf.toLp f) hE
 have hLocal (i:ℕ):=local_h1_of_actual_form_approximation C hG f hf a ha hEa hMass hErr i
 choose DX DY hmx hmy _hx _hy hK hW hLx hLy using hLocal
 obtain ⟨Vx,hVx,htx⟩:=exists_actual_raw_normalized_gradient_limit C hG a ha hEa (hf.toLp f) hErr 1 (Or.inl rfl)
 obtain ⟨Vy,hVy,hty⟩:=exists_actual_raw_normalized_gradient_limit C hG a ha hEa (hf.toLp f) hErr Complex.I (Or.inr rfl)
 obtain ⟨hex,hDX⟩:=identify_global_gradient_limit C a 1 DX hmx hLx Vx hVx htx
 obtain ⟨hey,hDY⟩:=identify_global_gradient_limit C a Complex.I DY hmy hLy Vy hVy hty
 refine ⟨DX,DY,hmx,hmy,original_filled_memLp_modified C f hf,hDX,hDY,
   fun i=>⟨hK i,hW i⟩,?_⟩
 have he:=global_gradient_limit_energy C hG a ha hEa (hf.toLp f) hValue Vx Vy hVx hVy htx hty
 rw [←he]
 apply lintegral_congr_ae
 filter_upwards [hex,hey] with p hx hy
 rw [hx,hy]

/-- The SAME extension for ANY genuine original weak H1 function.
Its full energy is exactly the original weak-gradient energy, and the
paper's original9/8 norm inequality holds without a smoothness premise. -/
theorem actual_original_weak_H1_extension
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (gx gy:Plane→ℂ)(hw:IsWeakGradient C.lift.group f gx gy)
 (hE:gradientEnergy C.lift.group gx gy<⊤):
 ∃DX DY:ℕ→Plane→ℂ,
  (∀i,Measurable (DX i)) ∧(∀i,Measurable (DY i)) ∧
  MemLp (extendFunction C f) 2 (filledModifiedMeasure C) ∧
  MemLp (arrayComponent C DX) 2 (filledModifiedMeasure C) ∧
  MemLp (arrayComponent C DY) 2 (filledModifiedMeasure C) ∧
  (∀i:ℕ,
   let U:=preferredDomain C (chartBase C i)
   let F:=preferredFunction C (chartBase C i) f
   (∀K:Set Plane,IsCompact K→K⊆U→
     MemLp F 2 (volume.restrict K) ∧MemLp (DX i) 2 (volume.restrict K) ∧
       MemLp (DY i) 2 (volume.restrict K)) ∧
   WeakGradientOn U F (DX i) (DY i)) ∧
  (∫⁻p,ENNReal.ofReal (‖arrayComponent C DX p‖^2+‖arrayComponent C DY p‖^2)
    ∂filledModifiedMeasure C)=gradientEnergy C.lift.group gx gy ∧
  (∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)≤
    9*(∫⁻p,ENNReal.ofReal (‖extendFunction C f p‖^2) ∂filledModifiedMeasure C)+
    8*gradientEnergy C.lift.group gx gy:=by
 have he:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)=
   gradientEnergy C.lift.group gx gy:=by
   rw [ApprovedClassical.actual_form_dictionary C.lift.group hG f hf,
     weakEnergy_eq_gradientEnergy C.lift.group hw]
 obtain ⟨DX,DY,hmx,hmy,hfF,hDx,hDy,hW,hEnergy⟩:=
   actual_general_filled_weak_H1_energy C hG f hf (by rwa [he])
 refine ⟨DX,DY,hmx,hmy,hfF,hDx,hDy,hW,?_,?_⟩
 · exact hEnergy.trans he
 · exact actual_original_weak_H1_norm_control C hG f hf gx gy hw

end WP.V5.Spectral.FilledWeakArray
