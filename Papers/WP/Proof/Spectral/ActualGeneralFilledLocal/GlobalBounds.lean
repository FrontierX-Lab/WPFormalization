import Papers.WP.Proof.Spectral.ActualGeneralFilledLocal.Local
import Papers.WP.Proof.Geometry.ActualFilledLinearH1.H1

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.GeneralFilledLocal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.ChartDerivativeCauchy WP.V5.Spectral.FilledLocalH1
open WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledLinearH1
open WP.V5.Geometry.ConformalNormal WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- At EVERY old point the genuine first-chart cotangents subtract.
No assertion about a nonsmooth center is needed. -/
lemma normalized_component_sub_at_old
 (f g:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet)
 (d:ℂ)(q:ActualPDE.Surface C.lift.group):
 filledComponent C (extendFunction C (f-g)) d (oldPoint C.lift.group q)=
  filledComponent C (extendFunction C f) d (oldPoint C.lift.group q)-
  filledComponent C (extendFunction C g) d (oldPoint C.lift.group q):=by
 let p:=oldPoint C.lift.group q
 let i:=chartIndex (actualAtlas C) p
 let z:=((actualAtlas C).chart i) p
 have hp:p∈((actualAtlas C).chart i).source:=chartIndex_mem (actualAtlas C) p
 have hz:z∈((actualAtlas C).chart i).target:=((actualAtlas C).chart i).map_source hp
 have hne:z≠0:=original_old_chart_coordinate_nonzero C (chartBase C i) q hp
 have hd:(fun w:ℂ=>extendFunction C (f-g) (((actualAtlas C).chart i).symm w))=
   (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w))-
   (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)):=by
   rw [original_extension_sub]
   rfl
 change fderiv ℝ _ z d/(Real.sqrt (pointWeight (actualWeight C) p):ℂ)=_
 rw [hd,fderiv_sub (original_chart_differentiable_safe C f hf i z hz hne)
   (original_chart_differentiable_safe C g hg i z hz hne),sub_apply,sub_div]
 rfl

lemma normalized_component_sub_ae
 (f g:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet)
 (d:ℂ):
 filledComponent C (extendFunction C (f-g)) d=ᵐ[filledModifiedMeasure C]
   filledComponent C (extendFunction C f) d-filledComponent C (extendFunction C g) d:=by
 rw [filledModifiedMeasure]
 apply (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff.mpr
 exact Eventually.of_forall (normalized_component_sub_at_old C f g hf hg d)

/-- The full normalized cotangent has its genuine modified-area L2
class, from original finite energy, with no derivative-integrability field. -/
lemma normalized_component_memLp
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
 (hE:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)<⊤)
 (d:ℂ)(hd:d=1 ∨ d=Complex.I):
 MemLp (filledComponent C (extendFunction C f) d) 2 (filledModifiedMeasure C):=by
 have ho:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f
   (hf.1.of_le (by simp)) q) ∂OrbitSurface.area C.lift.group)<⊤:=by
   rw [←actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf]
   exact hE
 have hm:=actual_filled_components_memLp C f (hf.1.of_le (by simp)) ho
 rw [actual_weight_area_eq_modified_measure C] at hm
 rcases hd with rfl|rfl
 · exact hm.1
 · exact hm.2

/-- The GLOBAL first-chart normalized derivative difference has squared
L2 norm bounded by the SAME original form difference, with exact factor1. -/
theorem normalized_component_eLpNorm_difference_sq_le
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f g:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
 (hg:ActualPDE.IsSmoothSquareIntegrable C.lift.group g)
 (d:ℂ)(hd:d=1 ∨ d=Complex.I):
 (eLpNorm (filledComponent C (extendFunction C f) d-filledComponent C (extendFunction C g) d)
    2 (filledModifiedMeasure C))^2≤
 WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f-hg.2.toLp g):=by
 have hfg:ActualPDE.IsSmoothSquareIntegrable C.lift.group (f-g):=by
   refine ⟨?_,hf.2.sub hg.2⟩
   rw [original_lift_sub]
   exact hf.1.sub hg.1
 have hm:=((filledComponent_measurable C (extendFunction C f) d).sub
   (filledComponent_measurable C (extendFunction C g) d)).aestronglyMeasurable (μ:=filledModifiedMeasure C)
 have hp:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal)) (by norm_num) hm
 have he:(eLpNorm (filledComponent C (extendFunction C f) d-filledComponent C (extendFunction C g) d)
    2 (filledModifiedMeasure C))^2=
   ∫⁻p,ENNReal.ofReal (‖filledComponent C (extendFunction C f) d p-
      filledComponent C (extendFunction C g) d p‖^2) ∂filledModifiedMeasure C:=by
   simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hp
 rw [he]
 calc
  _ = ∫⁻p,ENNReal.ofReal (‖filledComponent C (extendFunction C (f-g)) d p‖^2)
       ∂filledModifiedMeasure C:=by
     apply lintegral_congr_ae
     filter_upwards [normalized_component_sub_ae C f g (hf.1.of_le (by simp)) (hg.1.of_le (by simp)) d] with p hp
     rw [hp]
     rfl
  _ ≤ ∫⁻p,ENNReal.ofReal (actualFilledDensity C (extendFunction C (f-g)) p)
       ∂filledModifiedMeasure C:=by
     apply lintegral_mono
     intro p
     apply ENNReal.ofReal_le_ofReal
     rw [←filled_component_energy]
     rcases hd with rfl|rfl
     · exact le_add_of_nonneg_right (sq_nonneg _)
     · exact le_add_of_nonneg_left (sq_nonneg _)
  _ = _:=by
     rw [←actual_weight_area_eq_modified_measure C,
       actual_filled_dirichlet_energy C (f-g) (hfg.1.of_le (by simp)),
       ←actual_smooth_closed_energy_eq_surface_integral C.lift.group hG (f-g) hfg,
       MemLp.toLp_sub hf.2 hg.2]

end WP.V5.Spectral.GeneralFilledLocal
