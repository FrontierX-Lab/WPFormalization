import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventBoundedRadialTest
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DarbouxPointwise
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalSmoothness

/-! The explicit Green profile inverts the genuine original
hyperbolic differential expression after angular averaging. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => originalNativeAngularMean Γ l

private theorem original_angular_mean_bound (u : Q → ℂ) (M : ℝ)
    (hM : ∀ q, ‖u q‖ ≤ M) (z : ℍ) (r : ℝ) :
    ‖A r u (π z)‖ ≤ M := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  rw [originalNativeAngularMean_projection]
  simpa using norm_integral_le_of_norm_le_const (μ := rotationAngleLaw)
    (Filter.Eventually.of_forall (fun θ => hM (π (modelFrame (z, θ) • axis r))))

private theorem original_angular_mean_smooth_time (u : Q → ℂ) (z : ℍ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u)
      ActualPDE.upperHalfPlaneSet) :
    ContDiff ℝ 2 (fun r : ℝ => A r u (π z)) := by
  have hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => ActualPDE.zeroExtendedLift l.group (A p.1 u) p.2)
      (univ ×ˢ ActualPDE.upperHalfPlaneSet) :=
    originalNativeAngularMean_contDiffOn Γ l u hu
  have hComp := hU.comp (contDiff_id.prodMk (contDiff_const (c := (z : ℂ)))).contDiffOn
    (fun r (_ : r ∈ (univ : Set ℝ)) => ⟨mem_univ r,z.im_pos⟩)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => A r u (π z)) := by
    apply contDiffOn_univ.mp
    apply hComp.congr
    intro r _
    simp [ActualPDE.zeroExtendedLift,z.im_pos]
  exact hSmooth.of_le (by simp)

/-- The actual compact-core differential expression on the original
one-parameter quotient is inverted pointwise by its angular Green
readout, with the exact physical (2pi) normalization. -/
theorem original_angular_green_inverse (s : ℝ) (hs : 1 < s)
    (u v : Q → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u)
      ActualPDE.upperHalfPlaneSet)
    (hv : Continuous v)
    (hLap : ∀ w : ℍ, ActualPDE.positiveHyperbolicExpression l.group u w = v (π w))
    (M N : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) (hN : ∀ q, ‖v q‖ ≤ N) (z : ℍ) :
    (∫ r in Ioi (0 : ℝ), (((2 * Real.pi * Real.sinh r : ℝ) : ℂ) *
      freeHyperbolicGreenProfile (s : ℂ) r) *
      (A r v (π z) + ((s : ℂ) * ((s : ℂ) - 1)) * A r u (π z))) = u (π z) := by
  let φ (r : ℝ) := A r u (π z)
  let ψ (r : ℝ) := A r v (π z)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let b := ((2 * Real.pi : ℝ) : ℂ)
  have hφ : ContDiff ℝ 2 φ := original_angular_mean_smooth_time Γ l u z hu
  have hψ : Continuous ψ := by
    change Continuous ((fun p : ℝ × Q => A p.1 v p.2) ∘ fun r => (r, π z))
    exact (originalNativeAngularMean_continuous_joint Γ l v hv N hN).comp
      (continuous_id.prodMk continuous_const)
  have hForce (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun q : ℝ => (Real.sinh q : ℂ) * deriv φ q)
        (-((Real.sinh r : ℂ) * ψ r)) r := by
    simpa only [φ,ψ,Complex.real_smul,Complex.ofReal_neg,neg_mul] using
      originalNativeAngularMean_darboux Γ l u v hu hv hLap z hr
  have hId := free_hyperbolic_radial_green_bounded_test s hs φ ψ hφ hψ.continuousOn M N
    (fun r _ => original_angular_mean_bound Γ l u M hM z r)
    (fun r _ => original_angular_mean_bound Γ l v N hN z r) hForce
  have hφ₀ : φ 0 = u (π z) := by
    letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
    have hAxis : axis 0 = UpperHalfPlane.I := by apply UpperHalfPlane.ext_re_im <;> simp [axis]
    rw [show φ 0 = A 0 u (π z) by rfl,originalNativeAngularMean_projection,hAxis]
    have hFrame (θ : ℝ) : modelFrame (z, θ) • UpperHalfPlane.I = z :=
      modelFrame_smul_I (z, θ)
    simp_rw [hFrame]
    simp
  have hRearrange (r : ℝ) :
      (((2 * Real.pi * Real.sinh r : ℝ) : ℂ) * G r) * (ψ r + c * φ r) =
        b * ((Real.sinh r : ℂ) * G r * (ψ r + c * φ r)) := by
    dsimp only [b]
    push_cast
    ring
  change (∫ r in Ioi (0 : ℝ), (((2 * Real.pi * Real.sinh r : ℝ) : ℂ) * G r) *
    (ψ r + c * φ r)) = _
  simp_rw [hRearrange]
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  rw [integral_const_mul,hId,← mul_assoc,mul_inv_cancel₀ hb,one_mul,hφ₀]

end WP.V5.Spectral.SchulzeExact
