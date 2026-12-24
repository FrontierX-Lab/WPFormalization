import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenPeriodization

/-! Descent of the continuous, regularized two-point Green profile to
the original complete geometric quotient. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private def periodizedRadialProfile (Γ : Subgroup SL(2, ℝ)) (P : ℝ → ℂ) (z w : ℍ) : ℂ :=
  ∑' g : Γ, P (dist z (g • w))

private theorem periodized_radial_profile_change_lifts (Γ : Subgroup SL(2, ℝ)) (P : ℝ → ℂ)
    (z w : ℍ) (a b : Γ) :
    periodizedRadialProfile Γ P (a • z) (b • w) = periodizedRadialProfile Γ P z w := by
  let e := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  unfold periodizedRadialProfile
  rw [← e.tsum_eq]
  apply tsum_congr
  intro g
  congr 1
  change dist ((a : SL(2, ℝ)) • z)
      (((a * g * b⁻¹ : Γ) : SL(2, ℝ)) • ((b : SL(2, ℝ)) • w)) =
    dist z ((g : SL(2, ℝ)) • w)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
    (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]

/-- The original group sums the regularized difference before descent to
the two quotient points. -/
def orbitRegularizedGreenDifferenceKernel (Γ : Subgroup SL(2, ℝ)) (P : ℝ → ℂ)
    (p q : OrbitSurface Γ) : ℂ :=
  Quotient.liftOn₂ p q (periodizedRadialProfile Γ P) fun z w z' w' hz hw => by
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp (Quotient.sound hz)
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w w').mp (Quotient.sound hw)
    rw [← ha,← hb,periodized_radial_profile_change_lifts]

theorem orbit_regularized_green_difference_projection (Γ : Subgroup SL(2, ℝ))
    (P : ℝ → ℂ) (z w : ℍ) :
    orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ z)
      (OrbitSurface.projection Γ w) = ∑' g : Γ, P (dist z (g • w)) := rfl

/-- Away from the genuine quotient diagonal the regularized kernel is
exactly the difference of the original Green sums. -/
theorem actual_regularized_green_difference_off_diagonal (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s w : ℝ) (hs : 1 < s) (hw : 1 < w)
    (c : ℂ) (p q : OrbitSurface Γ) (hpq : p ≠ q) :
    let P := Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
    orbitRegularizedGreenDifferenceKernel Γ P p q =
      orbitHyperbolicGreenKernel Γ (s : ℂ) p q -
        orbitHyperbolicGreenKernel Γ (w : ℂ) p q := by
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ q
  let P := Function.update (fun r : ℝ =>
    freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  change orbitRegularizedGreenDifferenceKernel Γ P _ _ = _
  rw [orbit_regularized_green_difference_projection,orbit_hyperbolic_green_projection,
    orbit_hyperbolic_green_projection,periodizedHyperbolicGreenKernel,
    periodizedHyperbolicGreenKernel]
  have hS := (actual_free_green_lift_abs_summable Γ s hs x y).of_norm
  have hW := (actual_free_green_lift_abs_summable Γ w hw x y).of_norm
  rw [← hS.tsum_sub hW]
  apply tsum_congr
  intro g
  have hg : dist x (g • y) ≠ 0 := by
    intro he
    apply hpq
    rw [dist_eq_zero.mp he,OrbitSurface.projection_smul]
  exact Function.update_of_ne hg _ _

/-- The continuous difference kernel belongs to the original quotient.
The scalar at the coincident pair is determined by cancellation of the
common free diagonal singularity. -/
theorem actual_regularized_green_quotient_continuous (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s w : ℝ) (hs : 1 < s) (hw : 1 < w) :
    ∃ c : ℂ,
      let P := Function.update (fun r : ℝ =>
        freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
      Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel Γ P)) := by
  obtain ⟨c,hCont,_⟩ := actual_regularized_green_lift_continuous Γ s w hs hw
  refine ⟨c,?_⟩
  let g := OrbitSurface.isOpenQuotientMap_projection Γ
  exact (g.prodMap g).isQuotientMap.continuous_iff.mpr (by
    simpa only [Function.comp_def,Function.uncurry,Prod.map,
      orbit_regularized_green_difference_projection] using hCont)

end WP.V5.Spectral.SchulzeExact
