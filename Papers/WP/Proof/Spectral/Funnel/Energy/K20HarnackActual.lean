import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackMean
import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackBall

/-! The universal-cover estimate for K.20, in its original quantifiers. -/

noncomputable section
set_option autoImplicit false

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.FunnelModes

/-- The geometric Harnack bound for the lift of the actual eigensection. -/
theorem positive_hyperbolic_eigenfunction_harnack :
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (β : ℝ), 0 ≤ β → β ≤ 1 / 4 →
    ∀ (u : ActualPDE.Surface Γ → ℂ), ActualPDE.IsEigenSection Γ β u →
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) →
      ∀ z q : ℍ, (u (OrbitSurface.projection Γ z)).re ≤
        Real.exp (2 * dist z q) * (u (OrbitSurface.projection Γ q)).re := by
  intro Γ _ _ β hβ _ u hu hp z q
  let f (x : ℍ) := (u (OrbitSurface.projection Γ x)).re
  have hc : Continuous f := by
    have h := hu.1.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun x : ℍ => x.im_pos)
    have hcont : Continuous (fun x => u (OrbitSurface.projection Γ x)) := by
      exact h.congr fun x => by
        change ActualPDE.zeroExtendedLift Γ u (x : ℂ) = u (OrbitSurface.projection Γ x)
        simp only [ActualPDE.zeroExtendedLift, dite_eq_left (show 0 < (x : ℂ).im from x.im_pos)]
    exact Complex.continuous_re.comp hcont
  obtain ⟨P,hP⟩ := Harnack.angular_mean Γ β u hu (fun p => (hp p).2) z
  obtain ⟨Q,hQ⟩ := Harnack.angular_mean Γ β u hu (fun p => (hp p).2) q
  exact Harnack.compare_centers (P := P) (Q := Q) (z := z) (q := q) (f := f)
    hP hQ hβ hc
    (fun x => (hp _).2)

end WP.V5.Spectral.FunnelModes
