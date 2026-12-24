import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalRadialCutoffAdjoint
import Mathlib.MeasureTheory.Integral.Prod

/-! The radial cutoff form can be applied when the original Green row is
smooth only in the separated transition band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The auxiliary smooth cutoff is one on a neighborhood of the true
transition. This permits the true model kernel to be singular farther
away, where the original differential coefficient vanishes. -/
theorem separated_physical_radial_cutoff_differential_skew_integral
    (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) (hbK : HasCompactSupport b)
    (V : Set ℝ) (hV : IsOpen V)
    (ξ : ℝ → ℂ) (hξ : ContDiff ℝ 1 ξ) (hξV : tsupport ξ ⊆ V)
    (hξOne : ∀ a ∈ tsupport b, ξ =ᶠ[𝓝 a] fun _ => (1 : ℂ))
    (u v : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (hv : ContDiffOn ℝ 1 v V) :
    (∫ a, star (physicalRadialCutoffDifferential b v a) * u a) =
      -(∫ a, star (v a) * physicalRadialCutoffDifferential b u a) := by
  let w (a : ℝ) := ξ a * v a
  have hw : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.mpr fun a => by
    by_cases ha : a ∈ V
    · exact hξ.contDiffAt.mul (hv.contDiffAt (hV.mem_nhds ha))
    · have hOutside : a ∉ tsupport ξ := fun h => ha (hξV h)
      have hZero : w =ᶠ[𝓝 a] fun _ => (0 : ℂ) :=
        (notMem_tsupport_iff_eventuallyEq.mp hOutside).mono fun x hx => by simp [w,hx]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  have hS (a : ℝ) : star (physicalRadialCutoffDifferential b v a) * u a =
      star (physicalRadialCutoffDifferential b w a) * u a := by
    by_cases ha : a ∈ tsupport b
    · have hEq : w =ᶠ[𝓝 a] v := (hξOne a ha).mono fun x hx => by simp [w,hx]
      simp only [physicalRadialCutoffDifferential,hEq.self_of_nhds,hEq.deriv_eq]
    · have h0 : b a = 0 := image_eq_zero_of_notMem_tsupport ha
      have hD : deriv b a = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ha (tsupport_deriv_subset h))
      simp [physicalRadialCutoffDifferential,h0,hD]
  have hT (a : ℝ) : star (v a) * physicalRadialCutoffDifferential b u a =
      star (w a) * physicalRadialCutoffDifferential b u a := by
    by_cases ha : a ∈ tsupport b
    · simp [w,(hξOne a ha).self_of_nhds]
    · have h0 : b a = 0 := image_eq_zero_of_notMem_tsupport ha
      have hD : deriv b a = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ha (tsupport_deriv_subset h))
      simp [physicalRadialCutoffDifferential,h0,hD]
  rw [integral_congr_ae (Eventually.of_forall hS), integral_congr_ae (Eventually.of_forall hT)]
  exact physical_radial_cutoff_differential_skew_integral b hb hbK u w hu hw

private theorem physical_radial_cutoff_differential_star (b : ℝ → ℝ) (u : ℝ → ℂ)
    (a : ℝ) : physicalRadialCutoffDifferential b (fun x => star (u x)) a =
      star (physicalRadialCutoffDifferential b u a) := by
  rw [physicalRadialCutoffDifferential,deriv.star]
  simp only [physicalRadialCutoffDifferential, star_add, star_mul, star_ofNat,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- In the complete elementary model, physical Fubini and radial
integration by parts differentiate the genuine Green kernel rather than
the varying original resolvent test. The angular measure is untouched. -/
theorem separated_physical_radial_green_product
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [SigmaFinite ν]
    (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) (hbK : HasCompactSupport b)
    (V : Set ℝ) (hV : IsOpen V)
    (ξ : ℝ → ℂ) (hξ : ContDiff ℝ 1 ξ) (hξV : tsupport ξ ⊆ V)
    (hξOne : ∀ a ∈ tsupport b, ξ =ᶠ[𝓝 a] fun _ => (1 : ℂ))
    (u K : ℝ → Θ → ℂ)
    (hu : ∀ t, ContDiff ℝ 1 (fun a => u a t))
    (hK : ∀ t, ContDiffOn ℝ 1 (fun a => K a t) V)
    (hI : Integrable (fun p : ℝ × Θ => K p.1 p.2 *
      physicalRadialCutoffDifferential b (fun a => u a p.2) p.1) ((volume : Measure ℝ).prod ν))
    (hJ : Integrable (fun p : ℝ × Θ =>
      physicalRadialCutoffDifferential b (fun a => K a p.2) p.1 * u p.1 p.2)
      ((volume : Measure ℝ).prod ν)) :
    (∫ p : ℝ × Θ, K p.1 p.2 *
      physicalRadialCutoffDifferential b (fun a => u a p.2) p.1 ∂(volume : Measure ℝ).prod ν) =
      -(∫ p : ℝ × Θ, physicalRadialCutoffDifferential b (fun a => K a p.2) p.1 *
        u p.1 p.2 ∂(volume : Measure ℝ).prod ν) := by
  rw [integral_prod_symm _ hI, integral_prod_symm _ hJ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  have hK' : ContDiffOn ℝ 1 (fun a => star (K a t)) V :=
    Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hK t)
  have h := separated_physical_radial_cutoff_differential_skew_integral b hb hbK V hV
    ξ hξ hξV hξOne (fun a => u a t) (fun a => star (K a t)) (hu t) hK'
  simp only [physical_radial_cutoff_differential_star,star_star] at h
  rw [h,neg_neg]

end WP.V5.Spectral.SchulzeExact
