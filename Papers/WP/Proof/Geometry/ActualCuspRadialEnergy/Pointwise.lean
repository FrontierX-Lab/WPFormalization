import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Cotangent

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set
open scoped UpperHalfPlane MatrixGroups

variable (Γ:Subgroup SL(2,ℝ)) (f:ActualPDE.Surface Γ→ℂ)

lemma physicalPoint_coordinate (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2):
    (physicalPoint Y p:ℂ)=physicalCoordinate Y p:=by
  unfold physicalPoint physicalCoordinate
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < ((p.1:ℂ)+((Y+p.2:ℝ):ℂ)*Complex.I).im by simpa using hp)]

/-- The SAME original quotient gradient density in actual physical cusp
coordinates. No conformal factor or real/complex coefficient is omitted. -/
theorem physical_frame_energy (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    (Y+p.2)^2 * (‖fderiv ℝ (frameLift Γ f P) (physicalCoordinate Y p) 1‖^2 +
      ‖radialDerivative Γ f P Y p‖^2) =
    complexSurfaceGradientDensity Γ f hf
      (OrbitSurface.projection Γ (P • physicalPoint Y p)):=by
  let z:=physicalPoint Y p
  let g:=Matrix.SpecialLinearGroup.mapGL ℝ P
  have hg:0<g.val.det:=by simp [g]
  have hd:DifferentiableAt ℝ (ActualPDE.zeroExtendedLift Γ f) ((g • z:ℍ):ℂ):=
    (hf.differentiableOn (by norm_num)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)
  have he:=frame_derivative_energy g hg z (ActualPDE.zeroExtendedLift Γ f) hd
  rw [complexSurfaceGradientDensity_projection]
  have hact:(g • z:ℍ)=P • z:=rfl
  rw [hact] at he
  have hz:(z:ℂ)=physicalCoordinate Y p:=physicalPoint_coordinate Y p hp
  have him:z.im=Y+p.2:=by
    have hh:=congrArg Complex.im hz
    simpa [physicalCoordinate] using hh
  simpa only [him,hz,frameLift,radialDerivative,g,z] using he

/-- Actual radial energy is bounded by the existing complete complex
surface-gradient density, at every genuine positive-height point. -/
theorem radial_energy_le_gradient (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    ‖radialDerivative Γ f P Y p‖^2 ≤
      1/(Y+p.2)^2 * complexSurfaceGradientDensity Γ f hf
        (OrbitSurface.projection Γ (P • physicalPoint Y p)):=by
  rw [←physical_frame_energy Γ f P Y p hp hf]
  have hsq:(Y+p.2)^2≠0:=pow_ne_zero _ hp.ne'
  rw [←mul_assoc,one_div_mul_cancel hsq,one_mul]
  exact le_add_of_nonneg_left (sq_nonneg _)

end WP.V5.Spectral.CuspRadialEnergy
