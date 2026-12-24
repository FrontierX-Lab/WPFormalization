import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeGreenDiagonalCancellation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelDistanceProfile
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenQuotient

/-! The original Green difference has real continuous diagonal values
at the real initial resolvent parameters. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

/-- The actual free Green profile is real at positive distance and real
initial resolvent parameter. -/
theorem original_free_green_profile_im_eq_zero (s r : ℝ) (hs : 1 < s) (hr : 0 < r) :
    (freeHyperbolicGreenProfile (s : ℂ) r).im = 0 := by
  rw [free_hyperbolic_green_profile_abel_distance s r hs hr, Complex.ofReal_im]

/-- The actual continuous extension of the original Green difference on
the diagonal has a real value on the initial ray. -/
theorem original_free_green_relative_diagonal_im_eq_zero (s w : ℝ)
    (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (h : ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
    c.im = 0 := by
  let P := Function.update (fun r : ℝ =>
    freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  have hc : Tendsto (fun x => (P x).im) (𝓝[>] (0 : ℝ)) (𝓝 (P 0).im) :=
    (Complex.continuous_im.continuousAt.tendsto.comp (h 0 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).tendsto).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hEq : (fun x => (P x).im) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    change (P x).im = 0
    have hPx : P x = freeHyperbolicGreenProfile (s : ℂ) x -
        freeHyperbolicGreenProfile (w : ℂ) x :=
      Function.update_of_ne hx'.ne' _ _
    rw [hPx, Complex.sub_im,
      original_free_green_profile_im_eq_zero s x hs hx',
      original_free_green_profile_im_eq_zero w x hw hx', sub_zero]
  simpa [P] using tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds hEq

/-- The complex diagonal value is the inclusion of the actual real trace
value at the initial spectral arguments. -/
theorem original_free_green_relative_diagonal_ofReal (s w : ℝ)
    (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (h : ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
    (c.re : ℂ) = c := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, original_free_green_relative_diagonal_im_eq_zero s w hs hw c h]


/-- The true periodized original diagonal lies on the real line when both
resolvent arguments are real and the diagonal extension is continuous. -/
theorem original_regularized_green_diagonal_ofReal (Γ : Subgroup SL(2, ℝ))
    (s w : ℝ) (hs : 1 < s) (hw : 1 < w) (c : ℂ) (z : ℍ)
    (h : ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
    let P := Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
    let f := orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ z)
      (OrbitSurface.projection Γ z)
    (f.re : ℂ) = f := by
  intro P f
  have hP (ρ : ℝ) (hρ : 0 ≤ ρ) : (P ρ).im = 0 := by
    rcases hρ.eq_or_lt with he | hp
    · rw [← he, show P 0 = c from Function.update_self ..]
      exact original_free_green_relative_diagonal_im_eq_zero s w hs hw c h
    · have hValue : P ρ = freeHyperbolicGreenProfile (s : ℂ) ρ -
          freeHyperbolicGreenProfile (w : ℂ) ρ :=
        Function.update_of_ne hp.ne' _ _
      rw [hValue, Complex.sub_im, original_free_green_profile_im_eq_zero s ρ hs hp,
        original_free_green_profile_im_eq_zero w ρ hw hp, sub_zero]
  let F (a : Γ) := P (dist z (a • z))
  have hF (a : Γ) : ((F a).re : ℂ) = F a :=
    Complex.ext (Complex.ofReal_re _) (by
      change 0 = (P (dist z (a • z))).im
      exact (hP _ dist_nonneg).symm)
  have hSum : Complex.ofReal (∑' a : Γ, (F a).re) = ∑' a : Γ, F a := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hF
  have hIm : (∑' a : Γ, F a).im = 0 := by
    simpa only [Complex.ofReal_im] using (congrArg Complex.im hSum).symm
  dsimp only [f]
  rw [orbit_regularized_green_difference_projection]
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hIm])

end WP.V5.Spectral.SchulzeExact
