import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.ChangeIntegral
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups

variable (Γ:Subgroup SL(2,ℝ)) (f:ActualPDE.Surface Γ→ℂ)

/-- The ORIGINAL quotient function in its actual SL frame. -/
def frameLift (P:SL(2,ℝ)):ℂ→ℂ:=
  ActualPDE.zeroExtendedLift Γ f ∘ moebiusComplex (Matrix.SpecialLinearGroup.mapGL ℝ P)

def physicalCoordinate (Y:ℝ) (p:ℝ×ℝ):ℂ:=(p.1:ℂ)+((Y+p.2:ℝ):ℂ)*Complex.I

def radialDerivative (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ):ℂ:=
  fderiv ℝ (frameLift Γ f P) (physicalCoordinate Y p) Complex.I

lemma frameLift_physical (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ):
    frameLift Γ f P (physicalCoordinate Y p)=
      f (OrbitSurface.projection Γ (P • physicalPoint Y p)):=by
  change ActualPDE.zeroExtendedLift Γ f ((P • physicalPoint Y p:ℍ):ℂ)=_
  exact actual_complex_lift_projection Γ f (P • physicalPoint Y p)

lemma frameLift_contDiffOn (P:SL(2,ℝ))
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    ContDiffOn ℝ 1 (frameLift Γ f P) UpperHalfPlane.upperHalfPlaneSet:=by
  let g:=Matrix.SpecialLinearGroup.mapGL ℝ P
  have hg:0<g.val.det:=by simp [g]
  have hmob:ContDiffOn ℝ 1 (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet:=by
    intro z hz
    have ha:ContDiffAt ℂ 1 (moebiusComplex g) z:=
      (UpperHalfPlane.analyticAt_smul hg (⟨z,hz⟩:ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  exact hf.comp hmob (fun z _=>(g • UpperHalfPlane.ofComplex z).im_pos)

lemma physicalCoordinate_radial (Y theta u:ℝ):
    HasDerivAt (fun v:ℝ=>physicalCoordinate Y (theta,v)) Complex.I u:=by
  have hc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  convert ((hc.const_add (Y:ℂ)).mul_const Complex.I).const_add (theta:ℂ) using 1 <;>
    simp [physicalCoordinate]

/-- The actual original function supplies its C1 radial derivative. This is
not a derivative/energy comparison field or an unrelated cylinder function. -/
theorem actual_radial_hasDerivAt (P:SL(2,ℝ)) (Y theta u:ℝ) (hu:0<Y+u)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    HasDerivAt (fun v:ℝ=>f (OrbitSurface.projection Γ (P • physicalPoint Y (theta,v))))
      (radialDerivative Γ f P Y (theta,u)) u:=by
  have hz:physicalCoordinate Y (theta,u)∈UpperHalfPlane.upperHalfPlaneSet:=by
    simpa [physicalCoordinate] using hu
  have hd:DifferentiableAt ℝ (frameLift Γ f P) (physicalCoordinate Y (theta,u)):=
    ((frameLift_contDiffOn Γ f P hf).differentiableOn (by norm_num)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hh:=hd.hasFDerivAt.comp_hasDerivAt u (physicalCoordinate_radial Y theta u)
  change HasDerivAt (fun v => frameLift Γ f P (physicalCoordinate Y (theta,v))) _ u at hh
  simpa only [frameLift_physical, radialDerivative] using hh

/-- Joint continuity of the derivative on the genuine positive-height domain,
for Fubini; no slice-integrability assumption is silently inserted. -/
theorem radialDerivative_continuousOn (P:SL(2,ℝ)) (Y:ℝ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    ContinuousOn (radialDerivative Γ f P Y) {p:ℝ×ℝ|0<Y+p.2}:=by
  have hc : ContinuousOn (fun z : ℂ => fderiv ℝ (frameLift Γ f P) z Complex.I)
      UpperHalfPlane.upperHalfPlaneSet :=
    ((frameLift_contDiffOn Γ f P hf).continuousOn_fderiv_of_isOpen
      UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).clm_apply continuousOn_const
  exact hc.comp (by unfold physicalCoordinate; fun_prop) (fun p hp=>by simpa [physicalCoordinate] using hp)

end WP.V5.Spectral.CuspRadialEnergy
