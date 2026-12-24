import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Identification

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeakArray
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledGradient
open WP.V5.Spectral.GeneralFilledLocal WP.V5.Spectral.FilledL2Transfer
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

lemma raw_L2_mass_tendsto {X:Type*}[MeasurableSpace X](mu:Measure X)
 (F:ℕ→X→ℂ)(f:X→ℂ)(hF:∀j,MemLp (F j) 2 mu)(hf:MemLp f 2 mu)
 (h:Tendsto (fun j=>eLpNorm (F j-f) 2 mu) atTop (nhds 0)):
 Tendsto (fun j=>∫⁻p,ENNReal.ofReal (‖F j p‖^2) ∂mu) atTop
   (nhds (∫⁻p,ENNReal.ofReal (‖f p‖^2) ∂mu)):=by
 have ht:Tendsto (fun j=>(hF j).toLp (F j)) atTop (nhds (hf.toLp f)):=
   tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using h)
 have hs:=ENNReal.tendsto_ofReal (ht.norm.pow 2)
 rw [raw_mass_eq_ofReal_toLp_norm_sq mu f hf]
 exact hs.congr' (Eventually.of_forall fun j=>(raw_mass_eq_ofReal_toLp_norm_sq mu (F j) (hF j)).symm)

lemma complex_pair_mass_eq {X:Type*}[MeasurableSpace X](mu:Measure X)
 (f g:X→ℂ)(hf:AEStronglyMeasurable f mu):
 (∫⁻p,ENNReal.ofReal (‖f p‖^2+‖g p‖^2) ∂mu)=
  (∫⁻p,ENNReal.ofReal (‖f p‖^2) ∂mu)+(∫⁻p,ENNReal.ofReal (‖g p‖^2) ∂mu):=by
 simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
 exact lintegral_add_left' (hf.norm.pow 2).aemeasurable.ennreal_ofReal _

variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma smooth_normalized_pair_mass_eq_energy
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
 (∫⁻p,ENNReal.ofReal (‖filledComponent C (extendFunction C f) 1 p‖^2+
   ‖filledComponent C (extendFunction C f) Complex.I p‖^2) ∂filledModifiedMeasure C)=
 WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
 simp_rw [filled_component_energy]
 rw [←actual_weight_area_eq_modified_measure C,
   actual_filled_dirichlet_energy C f (hf.1.of_le (by simp)),
   actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf]

/-- Strong convergence of BOTH actual normalized cotangents preserves
the exact original form energy, rather than only a lower semicontinuous
bound or a loss of factor in the extension. -/
theorem global_gradient_limit_energy
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F j))
 (hE:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((hF j).2.toLp (F j))<⊤)
 (u:ActualOperator.H C.lift.group)
 (hValue:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
    ((hF j).2.toLp (F j))) atTop (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG u)))
 (Vx Vy:FilledPoint C.lift.group→ℂ)
 (hx:MemLp Vx 2 (filledModifiedMeasure C))(hy:MemLp Vy 2 (filledModifiedMeasure C))
 (htx:Tendsto (fun j=>eLpNorm (filledComponent C (extendFunction C (F j)) 1-Vx)
   2 (filledModifiedMeasure C)) atTop (nhds 0))
 (hty:Tendsto (fun j=>eLpNorm (filledComponent C (extendFunction C (F j)) Complex.I-Vy)
   2 (filledModifiedMeasure C)) atTop (nhds 0)):
 (∫⁻p,ENNReal.ofReal (‖Vx p‖^2+‖Vy p‖^2) ∂filledModifiedMeasure C)=
 WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG u:=by
 have hmx:=raw_L2_mass_tendsto (filledModifiedMeasure C) _ Vx
   (fun j=>normalized_component_memLp C hG (F j) (hF j) (hE j) 1 (Or.inl rfl)) hx htx
 have hmy:=raw_L2_mass_tendsto (filledModifiedMeasure C) _ Vy
   (fun j=>normalized_component_memLp C hG (F j) (hF j) (hE j) Complex.I (Or.inr rfl)) hy hty
 have hsum:=hmx.add hmy
 rw [←complex_pair_mass_eq _ Vx Vy hx.aestronglyMeasurable] at hsum
 have ht:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
    ((hF j).2.toLp (F j))) atTop
   (nhds (∫⁻p,ENNReal.ofReal (‖Vx p‖^2+‖Vy p‖^2) ∂filledModifiedMeasure C)):=by
   convert hsum using 1
   funext j
   rw [←complex_pair_mass_eq _ _ _
     (filledComponent_measurable C (extendFunction C (F j)) 1).aestronglyMeasurable]
   exact (smooth_normalized_pair_mass_eq_energy C hG (F j) (hF j)).symm
 exact tendsto_nhds_unique ht hValue

end WP.V5.Spectral.FilledWeakArray
