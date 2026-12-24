import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndObservedModeMass
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Both nesting restrictions observe the identical original small mode.
The fixed physical period preserves its exact original FD mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- On the support of the same original outer multiplier, both nested
observers read precisely the identical localized original vector. -/
theorem actual_nested_end_observer_readouts
    (H Γ : Subgroup SL(2, ℝ)) (hHΓ : H ≤ Γ)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (θ χ κ : OrbitSurface H → ℝ)
    (hχ : ∀ x, θ x * χ x = θ x) (hκ : ∀ x, θ x * κ x = θ x)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (T N : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space H)
    (hJ : ∀ f : ActualPDE.L2Space H, J f =ᵐ[OrbitSurface.area H] fun x => (θ x : ℂ) * f x)
    (hT : ∀ f : ActualPDE.L2Space Γ, T f =ᵐ[OrbitSurface.area H]
      fun x => (χ x : ℂ) * f (SubgroupLoops.inclusion H Γ hHΓ x))
    (hN : ∀ f : ActualPDE.L2Space Γ, N f =ᵐ[OrbitSurface.area H]
      fun x => (κ x : ℂ) * f (SubgroupLoops.inclusion H Γ hHΓ x)) :
    (∀ f : ActualPDE.L2Space Γ, J (T f) =ᵐ[OrbitSurface.area H]
      fun x => (θ x : ℂ) * f (SubgroupLoops.inclusion H Γ hHΓ x)) ∧ J.comp N = J.comp T := by
  have hLeft (f : ActualPDE.L2Space Γ) : J (T f) =ᵐ[OrbitSurface.area H]
      fun x => (θ x : ℂ) * f (SubgroupLoops.inclusion H Γ hHΓ x) := by
    filter_upwards [hJ (T f),hT f] with x h₁ h₂
    rw [h₁,h₂,← mul_assoc,← Complex.ofReal_mul,hχ]
  refine ⟨hLeft,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hRight : J (N f) =ᵐ[OrbitSurface.area H]
      fun x => (θ x : ℂ) * f (SubgroupLoops.inclusion H Γ hHΓ x) := by
    filter_upwards [hJ (N f),hN f] with x h₁ h₂
    rw [h₁,h₂,← mul_assoc,← Complex.ofReal_mul,hκ]
  exact hRight.trans (hLeft f).symm

/-- The signed comparison’s original localized pole is the rank-one
operator of the exact observed vector on the fixed measured period. -/
theorem actual_fixed_period_pole_is_observed_rankOne
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H Γ : Subgroup SL(2, ℝ)) (hHΓ : H ≤ Γ)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V)
    (θ : OrbitSurface H → ℝ)
    (hOff : ∀ q ∉ OrbitSurface.projection H '' V, θ q = 0)
    (hRead : ∀ x ∈ V, θ (OrbitSurface.projection H x) = J (OrbitSurface.projection Γ x))
    (E : ActualPDE.L2Space H →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (O₁ O₂ : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space H) (hO : O₂ = O₁)
    (u : ActualPDE.L2Space Γ)
    (hu : O₁ u =ᵐ[OrbitSurface.area H] fun q =>
      (θ q : ℂ) * u (SubgroupLoops.inclusion H Γ hHΓ q)) :
    let W₁ := E.toContinuousLinearMap.comp O₁
    let W₂ := E.toContinuousLinearMap.comp O₂
    let v := W₁ u
    W₁.comp ((rankOne ℂ u u).comp W₂.adjoint) = rankOne ℂ v v ∧
      ‖v‖ ^ 2 = ∫ x in OrbitSurface.fundamentalDomain Γ,
        J (OrbitSurface.projection Γ x) ^ 2 * ‖u (OrbitSurface.projection Γ x)‖ ^ 2 := by
  intro W₁ W₂ v
  have hW : W₂ = W₁ := by simp only [W₁,W₂,hO]
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    simp only [v,hW,comp_apply,rankOne_apply,map_smul,adjoint_inner_right]
  · change ‖E (O₁ u)‖ ^ 2 = _
    rw [E.norm_map]
    exact actual_end_observed_mode_norm_sq H Γ hHΓ V hV hSat hFibre J hJ u (O₁ u) _ hu
      (fun q hq => by rw [hOff q hq,Complex.ofReal_zero,zero_mul])
      (fun x hx => by rw [hRead x hx,SubgroupLoops.inclusion_projection])

end WP.V5.Spectral.SchulzeExact
