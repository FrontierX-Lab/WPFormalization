import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WindowConjugation
open WP.V5.Local WP.V5.Local.Representation

/-- Literal effective PSL action and actual hyperbolic displacement. -/
theorem displacement_inv (h : PSL2) : displacement h⁻¹=displacement h := by
  change dist UpperHalfPlane.I (h⁻¹ • UpperHalfPlane.I)=dist UpperHalfPlane.I (h • UpperHalfPlane.I)
  have he := (isometry_smul ℍ h).dist_eq UpperHalfPlane.I (h⁻¹ • UpperHalfPlane.I)
  simpa only [smul_inv_smul,dist_comm] using he.symm

/-- The original paper's enlargement constant 2, with no window/angle loss. -/
theorem displacement_conjugate_le (h a : PSL2) :
    displacement (h*a*h⁻¹) ≤ displacement a+2*displacement h := by
  have h₁ := dist_triangle UpperHalfPlane.I (h • UpperHalfPlane.I) ((h*a*h⁻¹) • UpperHalfPlane.I)
  have h₂ := dist_triangle (h • UpperHalfPlane.I) ((h*a) • UpperHalfPlane.I) ((h*a*h⁻¹) • UpperHalfPlane.I)
  have hm : dist (h • UpperHalfPlane.I) ((h*a) • UpperHalfPlane.I)=displacement a := by
    simpa only [mul_smul,smul_eq_act,displacement] using
      (isometry_smul ℍ h).dist_eq UpperHalfPlane.I (a • UpperHalfPlane.I)
  have hl : dist ((h*a) • UpperHalfPlane.I) ((h*a*h⁻¹) • UpperHalfPlane.I)=displacement h := by
    calc
      _ = dist UpperHalfPlane.I (h⁻¹ • UpperHalfPlane.I) := by
        simpa only [mul_smul] using
          (isometry_smul ℍ (h*a)).dist_eq UpperHalfPlane.I (h⁻¹ • UpperHalfPlane.I)
      _ = displacement h⁻¹ := rfl
      _ = displacement h := displacement_inv h
  change dist UpperHalfPlane.I ((h*a*h⁻¹) • UpperHalfPlane.I) ≤ displacement a+2*displacement h
  have hb : dist UpperHalfPlane.I (h • UpperHalfPlane.I)=displacement h := rfl
  linarith
end WP.V5.Local.WindowConjugation
