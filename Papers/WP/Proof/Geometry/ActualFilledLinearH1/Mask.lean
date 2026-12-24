import Papers.WP.Proof.Geometry.ActualFilledLinearH1.Linearity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLinearH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A FIXED domain/center mask, independent of f. It discards only the
irrelevant exterior and the one coordinate point zero; it never alters
an original nonzero coordinate or assumes differentiability at a center. -/
def maskedDerivative (p:FilledPoint C.lift.group) (f:OrbitSurface C.lift.group→ℂ)
    (d v:Plane) : ℝ := by
  classical
  exact if v∈preferredDomain C p ∧ v≠0 then (fderiv ℝ (preferredFunction C p f) v d).re else 0

lemma preferred_differentiable_safe (p:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (v:Plane) (hv:v∈preferredDomain C p ∧ v≠0) :
    DifferentiableAt ℝ (preferredFunction C p f) v := by
  have hz:Complex.measurableEquivRealProd.symm v≠0 := by
    intro h
    apply hv.2
    apply Complex.measurableEquivRealProd.symm.injective
    exact h
  obtain ⟨q,hq⟩:=preferred_nonzero_is_old C p _ hv.1 hz
  have hd:=original_chart_differentiable_at_old C f hf p _ hv.1 q hq
  change DifferentiableAt ℝ ((fun z:ℂ=>extendFunction C f ((chartAt ℂ p).symm z)) ∘
    Complex.equivRealProdCLM.symm) v
  exact hd.comp v Complex.equivRealProdCLM.symm.differentiableAt

/-- The fixed mask changes the actual derivative only on a Lebesgue
null set in its ORIGINAL coordinate domain. -/
theorem maskedDerivative_eq_ae (p:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ) (d:Plane) :
    maskedDerivative C p f d =ᵐ[volume.restrict (preferredDomain C p)]
      fun v=>(fderiv ℝ (preferredFunction C p f) v d).re := by
  classical
  have h0:∀ᵐv:Plane ∂volume.restrict (preferredDomain C p),v≠0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (preferredDomain_open C p).measurableSet,h0] with v hv hv0
  exact ite_eq_left ⟨hv,hv0⟩
end WP.V5.Spectral.FilledLinearH1
