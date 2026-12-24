import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicRadial
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage

/-! Literal deck periodization and Dirichlet unfolding of the free
hyperbolic Green rows. -/

noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

/-- Deck periodization of the exact free kernel, with the full group and
the genuine original hyperbolic squared-displacement coordinate. -/
def periodizedHyperbolicGreenKernel (Γ : Subgroup SL(2,ℝ)) (s : ℂ) (z w : ℍ) : ℂ :=
  ∑' γ : Γ, freeHyperbolicGreenProfile s (dist z (γ • w))

theorem periodized_hyperbolic_green_change_lifts (Γ : Subgroup SL(2,ℝ)) (s : ℂ)
    (z w : ℍ) (a b : Γ) :
    periodizedHyperbolicGreenKernel Γ s (a • z) (b • w) =
      periodizedHyperbolicGreenKernel Γ s z w := by
  let e := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  unfold periodizedHyperbolicGreenKernel
  rw [← e.tsum_eq]
  apply tsum_congr
  intro c
  congr 1
  change dist ((a : SL(2,ℝ)) • z)
      (((a*c*b⁻¹ : Γ) : SL(2,ℝ)) • ((b : SL(2,ℝ)) • w)) =
        dist z ((c : SL(2,ℝ)) • w)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
    (isometry_smul ℍ (a : SL(2,ℝ))).dist_eq]

/-- Descend the explicit Green kernel to two independently lifted
points of the physical original quotient. -/
def orbitHyperbolicGreenKernel (Γ : Subgroup SL(2,ℝ)) (s : ℂ) :
    OrbitSurface Γ → OrbitSurface Γ → ℂ :=
  fun p q => Quotient.liftOn₂ p q (periodizedHyperbolicGreenKernel Γ s) fun z w z' w' hz hw => by
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp (Quotient.sound hz)
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w w').mp (Quotient.sound hw)
    rw [← ha, ← hb, periodized_hyperbolic_green_change_lifts]

theorem orbit_hyperbolic_green_projection (Γ : Subgroup SL(2,ℝ)) (s : ℂ) (z w : ℍ) :
    orbitHyperbolicGreenKernel Γ s (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ w) =
      periodizedHyperbolicGreenKernel Γ s z w := rfl

/-- Unfold any absolutely integrable native plane row through the
literal original Dirichlet tessellation, including singular rows. -/
theorem actual_dirichlet_integral_tsum (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : ℍ → ℂ) (hF : Measurable F) (hI : Integrable F) :
    (∫ y in dirichletCell Γ UpperHalfPlane.I, ∑' a : Γ, F (a • y)) = ∫ y : ℍ, F y := by
  let D := dirichletCell Γ UpperHalfPlane.I
  have hD := isFundamentalDomain_dirichletCell Γ UpperHalfPlane.I
  have hMeas (a : Γ) : AEStronglyMeasurable (fun y : ℍ => F (a • y))
      ((volume : Measure ℍ).restrict D) :=
    (hF.comp (continuous_const_smul a).measurable).aestronglyMeasurable
  have hAbs : (∑' a : Γ, ∫⁻ y in D, ‖F (a • y)‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hD.lintegral_eq_tsum'' (fun y => ‖F y‖ₑ)]
    exact hI.2.ne
  rw [MeasureTheory.integral_tsum hMeas hAbs, ← hD.integral_eq_tsum'' F hI]

/-- With native integrability of the free row, the true quotient
periodization unfolds in the measured Dirichlet coordinates. -/
theorem actual_dirichlet_integral_green_row (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (s : ℂ) (z : ℍ) (u : OrbitSurface Γ → ℂ)
    (hF : Measurable (fun y : ℍ => freeHyperbolicGreenProfile s (dist z y) *
      u (OrbitSurface.projection Γ y)))
    (hI : Integrable (fun y : ℍ => freeHyperbolicGreenProfile s (dist z y) *
      u (OrbitSurface.projection Γ y))) :
    (∫ y in dirichletCell Γ UpperHalfPlane.I,
      orbitHyperbolicGreenKernel Γ s (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ y) *
        u (OrbitSurface.projection Γ y)) =
      ∫ y : ℍ, freeHyperbolicGreenProfile s (dist z y) * u (OrbitSurface.projection Γ y) := by
  have hEq (y : ℍ) (a : Γ) :
      OrbitSurface.projection Γ (a • y) = OrbitSurface.projection Γ y :=
    ((OrbitSurface.projection_eq_iff Γ y (a • y)).mpr ⟨a, rfl⟩).symm
  have hPeriod (y : ℍ) : orbitHyperbolicGreenKernel Γ s
      (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ y) * u (OrbitSurface.projection Γ y) =
        ∑' a : Γ, freeHyperbolicGreenProfile s (dist z (a • y)) *
          u (OrbitSurface.projection Γ (a • y)) := by
    rw [orbit_hyperbolic_green_projection,periodizedHyperbolicGreenKernel,← tsum_mul_right]
    exact tsum_congr (fun a => by rw [hEq y a])
  simp_rw [hPeriod]
  exact actual_dirichlet_integral_tsum Γ _ hF hI

end WP.V5.Spectral.SchulzeExact
