import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalFactorEnvelope
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPinchingPhysicalOperatorFamily
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousMovingAdjointRows

/-! On each actual compact end window the true radial cutoff defines
one measured operator family and both exact Hilbert row readouts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal ComplexConjugate ContDiff

namespace WP.V5.Spectral.SchulzeExact

/-- Choose the physical operator corresponding to an original smooth
radial cutoff and retain continuous adjoint rows over the fixed output basis. -/
theorem exists_actual_physical_band_operator_of_profiles
    {T I J : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T] [Countable I]
    (ell : T → ℝ) (hEll : Continuous ell) (he₀ : ∀ t, 0 ≤ ell t)
    (A A₁ B : ℝ) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpen : ∀ t, ell t = 0 → B ≤ A / 2 ∧ B < 1)
    (θ κ : ℝ → ℝ) (hθ : Measurable θ) (hθB : ∀ b, ‖θ b‖ ≤ 1) (hκ : ContDiff ℝ ∞ κ)
    (hLocal : ∀ z₀ ∈ {z : ℂ | 1 / 2 < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | 1 / 2 < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ (t : T) (z : ℂ), z ∈ V → ∀ a b u v : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell t) a b (u-v)‖ +
          ‖pinchingSeparatedNormalRow z (ell t) a b (u-v)‖ ≤ ‖W b‖)
    (e : HilbertBasis I ℂ (Lp ℂ 2 (literalPinchingBandArea A A₁)))
    (f : HilbertBasis J ℂ (Lp ℂ 2 literalPinchingFullArea)) :
    let μ := literalPinchingFullArea
    let ν := literalPinchingBandArea A A₁
    let D := {z : ℂ | 1 / 2 < z.re}
    let F (t : T) (z : ℂ) :=
      literalPinchingCutoffKernel z (ell t) A A₁ B θ (deriv κ) (deriv (deriv κ))
    ∃ K : T → ℂ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      (∀ t z, z ∈ D → ∀ g : Lp ℂ 2 ν, K t z g =ᵐ[μ] fun x => ∫ y, F t z (x,y) * g y ∂ν) ∧
      (∀ t, AnalyticOnNhd ℂ (K t) D) ∧ Continuous (fun p : T × D => K p.1 p.2.val) ∧
      ∃ v : T × D → lp (fun _ : J => Lp ℂ 2 ν) 2,
        Continuous v ∧ ∀ p i, v p i = (K p.1 p.2.val).adjoint (f i) := by
  intro μ ν D F
  obtain ⟨C,hC,hCoeff⟩ :=
    physical_radial_cutoff_compact_coefficient_bound ell hEll A A₁ B θ κ hθB hκ
  have hD : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.mp hκ).2
  have hD₂ : ContDiff ℝ ∞ (deriv (deriv κ)) := (contDiff_infty_iff_deriv.mp hD).2
  obtain ⟨K,hK,hKA,hKC,u,hu,hU⟩ := exists_actual_pinching_physical_operator_family ell hEll he₀
    A A₁ B hA hAA hBA hOpen θ (deriv κ) (deriv (deriv κ)) hθ hD.continuous.measurable
    hD₂.continuous.measurable C hC hCoeff hLocal e
  obtain ⟨v,hv,hV⟩ := exists_continuous_moving_adjoint_rows e f
    (fun p : T × D => K p.1 p.2.val) u hu hU
  exact ⟨K,hK,hKA,hKC,v,hv,hV⟩

end WP.V5.Spectral.SchulzeExact
