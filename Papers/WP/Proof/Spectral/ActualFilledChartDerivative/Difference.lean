import Papers.WP.Proof.Spectral.ActualFilledChartEnergy.Energy
import Papers.WP.Proof.Geometry.ActualFilledLinearH1.DerivativeMap

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartDerivativeCauchy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.FilledChartControl WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma original_chart_differentiable_safe (f:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (i:ℕ)(z:ℂ)(hz:z∈((actualAtlas C).chart i).target)(hne:z≠0):
 DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z:=by
 let p:=chartBase C i
 have hp:Complex.measurableEquivRealProd z∈preferredDomain C p ∧
   Complex.measurableEquivRealProd z≠0:=by
   constructor
   · change Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z)∈(chartAt ℂ p).target
     rw [Complex.measurableEquivRealProd.symm_apply_apply]
     exact hz
   · intro h
     apply hne
     apply Complex.ext
     · exact congrArg Prod.fst h
     · exact congrArg Prod.snd h
 have hd:=preferred_differentiable_safe C p f hf (Complex.measurableEquivRealProd z) hp
 convert hd.comp z Complex.equivRealProdCLM.differentiableAt using 1
 funext w
 simp only [Function.comp_def,preferredFunction,
   Complex.measurableEquivRealProd_symm_apply]
 rfl

lemma original_extension_sub (f g:OrbitSurface C.lift.group→ℂ):
 extendFunction C (f-g)=extendFunction C f-extendFunction C g:=by
 funext p
 cases p with
 | inl q=>
   change extendFunction C (f-g) (oldPoint C.lift.group q)=
     extendFunction C f (oldPoint C.lift.group q)-extendFunction C g (oldPoint C.lift.group q)
   rw [extendFunction_old,extendFunction_old,extendFunction_old]
   rfl
 | inr c=>
   change extendFunction C (f-g) (newPoint C.lift.group c)=
     extendFunction C f (newPoint C.lift.group c)-extendFunction C g (newPoint C.lift.group c)
   rw [extend_new_zero,extend_new_zero,extend_new_zero,sub_self]

/-- Coordinate derivatives subtract genuinely AE on the original FULL
target. The possibly nonsmooth centre is excluded by zero Lebesgue mass,
not by a false totalized Frechet-linearity assertion at that point. -/
theorem original_chart_derivative_sub_ae
 (f g:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet)
 (i:ℕ)(d:ℂ):
 (fun z=>fderiv ℝ (fun w:ℂ=>extendFunction C (f-g) (((actualAtlas C).chart i).symm w)) z d)=ᵐ[
   volume.restrict ((actualAtlas C).chart i).target]
   (fun z=>fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
     fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d):=by
 have hzero:∀ᵐz:ℂ ∂(volume:Measure ℂ),z≠0:=by
   apply ae_iff.mpr
   simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (0:ℂ))
 filter_upwards [ae_restrict_of_ae hzero,
   ae_restrict_mem ((actualAtlas C).chart i).open_target.measurableSet] with z hz hzt
 have hdiff:(fun w:ℂ=>extendFunction C (f-g) (((actualAtlas C).chart i).symm w))=
   (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w))-
     (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)):=by
   rw [original_extension_sub]
   rfl
 rw [hdiff,fderiv_sub (original_chart_differentiable_safe C f hf i z hzt hz)
   (original_chart_differentiable_safe C g hg i z hzt hz),sub_apply]

lemma original_lift_sub (f g:OrbitSurface C.lift.group→ℂ):
 ActualPDE.zeroExtendedLift C.lift.group (f-g)=
   ActualPDE.zeroExtendedLift C.lift.group f-ActualPDE.zeroExtendedLift C.lift.group g:=by
 funext z
 by_cases hz:0<z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

lemma original_lift_sub_C1 (f g:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet):
 ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group (f-g)) UpperHalfPlane.upperHalfPlaneSet:=by
 rw [original_lift_sub]
 exact hf.sub hg

/-- The actual L2 mass of a difference of chart derivatives is bounded
by the original energy of the SAME difference, with factor1. The old
function need only be upstairs C1; centre derivatives are compared AE. -/
theorem original_chart_derivative_difference_mass_le
 (f g:OrbitSurface C.lift.group→ℂ)
 (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
 (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet)
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 (∫⁻z in ((actualAtlas C).chart i).target,ENNReal.ofReal
   (‖fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
     fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d‖^2))≤
   ∫⁻q,ENNReal.ofReal (WP.V5.Stage1.FermiCollar.complexSurfaceGradientDensity C.lift.group (f-g)
     (original_lift_sub_C1 C f g hf hg) q) ∂OrbitSurface.area C.lift.group:=by
 have he:=original_chart_derivative_sub_ae C f g hf hg i d
 calc
  _ = ∫⁻z in ((actualAtlas C).chart i).target,ENNReal.ofReal
    (‖fderiv ℝ (fun w:ℂ=>extendFunction C (f-g) (((actualAtlas C).chart i).symm w)) z d‖^2):=by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  _ ≤ ∫⁻z in ((actualAtlas C).chart i).target,ENNReal.ofReal
    (WP.V5.Spectral.CuspEuclideanArea.euclideanEnergy
      (fun w:ℂ=>extendFunction C (f-g) (((actualAtlas C).chart i).symm w)) z):=by
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    rcases hd with rfl|rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  _ ≤ _:=actual_chart_dirichlet_le_original C (f-g) (original_lift_sub_C1 C f g hf hg) i

end WP.V5.Spectral.ChartDerivativeCauchy
