import Papers.WP.Proof.Local.FrameAreaTransport.Iwasawa
import Papers.WP.Proof.Local.FrameRight.Quotient

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FrameArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- The ORIGINAL positive Iwasawa section, with no measurable choice. -/
def uprightFrame (z : ℍ) : PSL2 := QuotientGroup.mk (UpperHalfPlane.toSL2R z)

@[fun_prop] theorem continuous_uprightFrame : Continuous uprightFrame :=
  QuotientGroup.continuous_mk.comp UpperHalfPlane.continuous_toSL2R

@[simp] theorem uprightFrame_smul_I (z : ℍ) : uprightFrame z • UpperHalfPlane.I = z := by
  simp only [uprightFrame,mk_smul,UpperHalfPlane.toSL2R_smul_I]

/-- The true frame read map gives the actual whole-group composition law. -/
theorem reframedSurface_mul (Γ : SurfaceGroup) (p k : PSL2) :
    reframedSurface Γ (p*k)=reframedSurface (reframedSurface Γ p) k := by
  simpa only [FrameRight.frameRight_projection,FrameRight.readFrameSurface_projection] using
    FrameRight.readFrameSurface_right Γ k (frameProjection Γ p)

/-- A test invariant under actual root-fixing orientation-preserving frame
changes loses its angle variable. This is a pointwise geometric condition on
an unframed test, not an incoming transport identity. -/
theorem rotated_swap_eq_upright
    (F : SurfaceGroup × ℍ → ℝ≥0∞)
    (hK : ∀ (Γ : SurfaceGroup) (k : PSL2), k • UpperHalfPlane.I=UpperHalfPlane.I →
      ∀ z : ℍ, F (reframedSurface Γ k,k⁻¹ • z)=F (Γ,z))
    (Γ : SurfaceGroup) (z : ℍ) (θ : ℝ) :
    F (reframedSurface Γ (modelFrame (z,θ)),(modelFrame (z,θ))⁻¹ • UpperHalfPlane.I)=
      F (reframedSurface Γ (uprightFrame z),(uprightFrame z)⁻¹ • UpperHalfPlane.I) := by
  let k : PSL2 := QuotientGroup.mk (rotation θ)
  have hk : k • UpperHalfPlane.I=UpperHalfPlane.I := by
    change (QuotientGroup.mk (rotation θ) : PSL2) • UpperHalfPlane.I=UpperHalfPlane.I
    rw [mk_smul,rotation_smul_I]
  change F (reframedSurface Γ (uprightFrame z*k),(uprightFrame z*k)⁻¹ • UpperHalfPlane.I)=_
  rw [reframedSurface_mul,mul_inv_rev,mul_smul]
  exact hK (reframedSurface Γ (uprightFrame z)) k hk _

end WP.V5.Local.FrameArea
