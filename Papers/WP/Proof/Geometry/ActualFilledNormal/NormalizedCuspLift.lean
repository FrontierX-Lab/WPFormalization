import Papers.WP.Proof.Geometry.HoroballPeriodStrip

/-! An actual upper-half-plane isometry conjugating the unit cusp action
acts by a horizontal translation or reflection in the physical frames. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

/-- Exact normal form at every point, deduced from the old hyperbolic
isometry and the two possible orientations of the same primitive period. -/
theorem normal_cusp_lift_coordinates (E : ℍ ≃ᵢ ℍ) (σ τ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hDeck : ∀ z : ℍ, E (σ +ᵥ z) = τ +ᵥ E z) :
    ∀ z : ℍ, (E z).im = z.im ∧
      (E z).re = (σ*τ)*z.re + (E UpperHalfPlane.I).re := by
  have hAbsσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hAbsτ : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hY (x : ℍ) : (E x).im = x.im := by
    have h := E.dist_eq x (σ +ᵥ x)
    rw [hDeck,horizontal_displacement,horizontal_displacement,hAbsσ,hAbsτ] at h
    have hd : Real.arsinh (1 / (2 * (E x).im)) = Real.arsinh (1 / (2 * x.im)) := by linarith
    have h' := Real.arsinh_injective hd
    have hy₁ : 0 < 2*(E x).im := by positivity [(E x).im_pos]
    have hy₂ : 0 < 2*x.im := by positivity [x.im_pos]
    field_simp [hy₁.ne',hy₂.ne'] at h'
    linarith
  have hSq (x y : ℍ) : ((E x).re - (E y).re)^2 = (x.re - y.re)^2 := by
    have h := congrArg Real.cosh (E.dist_eq x y)
    rw [UpperHalfPlane.cosh_dist',UpperHalfPlane.cosh_dist',hY,hY] at h
    have hden : 2*x.im*y.im ≠ 0 := by positivity
    have hNum := (div_left_inj' hden).mp h
    linarith only [hNum]
  intro z
  refine ⟨hY z,?_⟩
  have h₁ := hSq z UpperHalfPlane.I
  have h₂ := hSq z (σ +ᵥ UpperHalfPlane.I)
  rw [hDeck] at h₂
  simp only [UpperHalfPlane.I_re,UpperHalfPlane.vadd_re, add_zero, sub_zero] at h₁ h₂
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> nlinarith only [h₁,h₂]

end WP.V5.Spectral.ActualFilledNormal
