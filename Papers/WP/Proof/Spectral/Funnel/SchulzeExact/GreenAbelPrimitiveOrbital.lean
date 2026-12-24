import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelDistanceProfile
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelFermiSection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact real Green orbital coefficient in hyperbolic Fermi coordinates. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

private def orbitalAbelKernel (s : ℝ) (d : ℝ → ℝ) (u x : ℝ) : ℝ :=
  if d x < u then greenAbelDistanceIntegrand s (d x) u else 0

private theorem orbitalAbelKernel_nonneg (s : ℝ) (d : ℝ → ℝ) (u x : ℝ) :
    0 ≤ orbitalAbelKernel s d u x := by
  unfold orbitalAbelKernel
  split
  · exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · exact le_rfl

private theorem transverse_orbit_lower (L : ℝ) (hL : 0 < L) (d : ℝ → ℝ)
    (hD : ∀ x, 0 < d x)
    (hCos : ∀ x, Real.cosh (d x) = Real.cosh L + (Real.cosh L - 1) * x ^ 2)
    (x : ℝ) : L ≤ d x := by
  by_contra! h
  have hA : 0 < Real.cosh L - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hL.ne')
  have hC := Real.cosh_strictMonoOn (hD x).le hL.le h
  rw [hCos] at hC
  exact (not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg hA.le (sq_nonneg x)))) hC

private theorem transverse_distance_Ioo (L : ℝ) (hL : 0 < L) (d : ℝ → ℝ)
    (hD : ∀ x, 0 < d x)
    (hCos : ∀ x, Real.cosh (d x) = Real.cosh L + (Real.cosh L - 1) * x ^ 2)
    (u : ℝ) (hu : L < u) (x : ℝ) :
    d x < u ↔ x ∈ Ioo (-Real.sqrt ((Real.cosh u - Real.cosh L) / (Real.cosh L - 1)))
      (Real.sqrt ((Real.cosh u - Real.cosh L) / (Real.cosh L - 1))) := by
  let a := Real.cosh L - 1
  let C := Real.cosh u - Real.cosh L
  let R := Real.sqrt (C / a)
  have ha : 0 < a := sub_pos.mpr (Real.one_lt_cosh.mpr hL.ne')
  have hC : 0 < C := sub_pos.mpr (Real.cosh_strictMonoOn hL.le (hL.trans hu).le hu)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hC ha)
  have hCosLt : (d x < u) ↔ Real.cosh (d x) < Real.cosh u := by
    rw [Real.cosh_lt_cosh,abs_of_pos (hD x),abs_of_pos (hL.trans hu)]
  change d x < u ↔ x ∈ Ioo (-R) R
  rw [hCosLt,hCos,mem_Ioo,← abs_lt]
  have hS : |x| < R ↔ x ^ 2 < C / a := by
    rw [← sq_lt_sq₀ (abs_nonneg x) hR.le, sq_abs, show R ^ 2 = C / a from
      Real.sq_sqrt (div_nonneg hC.le ha.le)]
  rw [hS,lt_div_iff₀ ha]
  change Real.cosh L + a * x ^ 2 < Real.cosh u ↔ x ^ 2 * a < Real.cosh u - Real.cosh L
  constructor <;> intro h <;> linarith

private theorem orbitalAbelKernel_section (s L : ℝ) (hL : 0 < L) (d : ℝ → ℝ)
    (hD : ∀ x, 0 < d x)
    (hCos : ∀ x, Real.cosh (d x) = Real.cosh L + (Real.cosh L - 1) * x ^ 2)
    (u : ℝ) :
    Integrable (orbitalAbelKernel s d u) ∧
      (∫ x, orbitalAbelKernel s d u x) =
      (Ioi L).indicator (fun v => (Real.pi / Real.sqrt (Real.cosh L - 1)) *
        Real.exp (-(s-1/2)*v)) u := by
  by_cases hu : L < u
  · let a := Real.cosh L - 1
    let C := Real.cosh u - Real.cosh L
    let R := Real.sqrt (C / a)
    let E := Real.exp (-(s-1/2)*u)
    let F (x : ℝ) := (Real.sqrt (C-a*x^2))⁻¹
    have ha : 0 < a := sub_pos.mpr (Real.one_lt_cosh.mpr hL.ne')
    have hC : 0 < C := sub_pos.mpr (Real.cosh_strictMonoOn hL.le (hL.trans hu).le hu)
    obtain ⟨hInt,hF⟩ := green_abel_fermi_cross_section a C ha hC
    have hEq : orbitalAbelKernel s d u = (Ioo (-R) R).indicator (fun x => E * F x) := by
      funext x
      have hRegion : d x < u ↔ x ∈ Ioo (-R) R := transverse_distance_Ioo L hL d hD hCos u hu x
      by_cases hx : x ∈ Ioo (-R) R
      · rw [orbitalAbelKernel,if_pos (hRegion.mpr hx),indicator_of_mem hx]
        simp only [greenAbelDistanceIntegrand,F,E,C,a,hCos,sub_add_eq_sub_sub,div_eq_mul_inv]
      · rw [orbitalAbelKernel,if_neg (fun h => hx (hRegion.mp h)),indicator_of_notMem hx]
    rw [hEq,indicator_of_mem (mem_Ioi.mpr hu)]
    have hIntE : IntegrableOn (fun x => E * F x) (Ioo (-R) R) := hInt.const_mul E
    refine ⟨hIntE.integrable_indicator measurableSet_Ioo,?_⟩
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    change E * (∫ x in Ioo (-R) R, F x) = _
    rw [hF]
    exact mul_comm _ _
  · have hEq : orbitalAbelKernel s d u = 0 := by
      funext x
      have hn : ¬ d x < u := not_lt_of_ge ((le_of_not_gt hu).trans (transverse_orbit_lower L hL d hD hCos x))
      simp [orbitalAbelKernel,hn]
    rw [hEq,indicator_of_notMem (show u ∉ Ioi L from hu)]
    simp

set_option maxHeartbeats 550000 in
/-- The geometric Green orbital integral equals the exact primitive
resolvent weight for a hyperbolic translation, in the literal signed
Fermi transverse variable. -/
theorem free_hyperbolic_green_primitive_orbital (s L : ℝ) (hs : 1 < s) (hL : 0 < L)
    (d : ℝ → ℝ) (hd : Continuous d) (hD : ∀ x, 0 < d x)
    (hCos : ∀ x, Real.cosh (d x) = Real.cosh L + (Real.cosh L - 1) * x ^ 2) :
    Integrable (fun x : ℝ => freeHyperbolicGreenProfile (s : ℂ) (d x)) ∧
    (∫ x : ℝ, freeHyperbolicGreenProfile (s : ℂ) (d x)) =
      (((Real.exp (-(s-1/2)*L) / ((2*s-1) * (2 * Real.sinh (L/2)))) : ℝ) : ℂ) := by
  let K := orbitalAbelKernel s d
  let a := Real.cosh L - 1
  let κ := s - 1/2
  let V (u : ℝ) := (Real.pi / Real.sqrt a) * Real.exp (-κ*u)
  let c := (2 * Real.pi * Real.sqrt 2)⁻¹
  have hKmeas : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure ℝ).prod volume) := by
    let U : Set (ℝ × ℝ) := {p | d p.2 < p.1}
    have hOpen : IsOpen U := isOpen_lt (hd.comp continuous_snd) continuous_fst
    have hNum : Continuous (fun p : ℝ × ℝ => Real.exp (-κ*p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    have hDen : Continuous (fun p : ℝ × ℝ => Real.sqrt (Real.cosh p.1 - Real.cosh (d p.2))) :=
      Real.continuous_sqrt.comp ((Real.continuous_cosh.comp continuous_fst).sub
        (Real.continuous_cosh.comp (hd.comp continuous_snd)))
    have hM := (hNum.measurable.div hDen.measurable).indicator hOpen.measurableSet
    exact hM.aestronglyMeasurable
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hVOn : IntegrableOn V (Ioi L) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) L).const_mul (Real.pi / Real.sqrt a)
  have hV : Integrable ((Ioi L).indicator V) :=
    hVOn.integrable_indicator measurableSet_Ioi
  have hSec (u : ℝ) := orbitalAbelKernel_section s L hL d hD hCos u
  have hXIntegral (u : ℝ) : (∫ x, ‖K u x‖) = (Ioi L).indicator V u := by
    have hN (x : ℝ) : ‖K u x‖ = K u x := Real.norm_of_nonneg (orbitalAbelKernel_nonneg s d u x)
    simp_rw [hN]
    exact (hSec u).2
  have hKI : Integrable (Function.uncurry K) ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hKmeas).mpr ⟨ae_of_all _ (fun u => (hSec u).1), by
      change Integrable (fun u => ∫ x, ‖K u x‖)
      simp only [hXIntegral]
      exact hV⟩
  have hRow (x : ℝ) : freeHyperbolicGreenProfile (s : ℂ) (d x) = ((c * ∫ u, K u x : ℝ) : ℂ) := by
    rw [free_hyperbolic_green_profile_abel_distance s (d x) hs (hD x),← integral_indicator measurableSet_Ioi]
    rfl
  have hMain : (∫ x : ℝ, freeHyperbolicGreenProfile (s : ℂ) (d x)) =
      (((c * ∫ u, (Ioi L).indicator V u) : ℝ) : ℂ) := by
    simp_rw [hRow]
    rw [integral_complex_ofReal,integral_const_mul,← integral_integral_swap hKI]
    simp_rw [show ∀ u, (∫ x, K u x) = (Ioi L).indicator V u from fun u => (hSec u).2]
  refine ⟨?_,?_⟩
  · simp_rw [hRow]
    exact ((hKI.integral_prod_right).const_mul c).ofReal
  rw [hMain]
  congr 1
  rw [integral_indicator measurableSet_Ioi]
  change c * (∫ u in Ioi L, (Real.pi / Real.sqrt a) * Real.exp (-κ*u)) = _
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hκ)]
  have haS : a = 2 * Real.sinh (L/2)^2 := by
    dsimp [a]
    have hEq := Real.cosh_two_mul (L/2)
    rw [show 2*(L/2) = L by ring] at hEq
    nlinarith only [hEq,Real.cosh_sq_sub_sinh_sq (L/2)]
  have hSinh : 0 < Real.sinh (L/2) := Real.sinh_pos_iff.mpr (half_pos hL)
  have hSqrt : Real.sqrt a = Real.sqrt 2 * Real.sinh (L/2) := by
    rw [haS,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_sq_eq_abs,abs_of_pos hSinh]
  have hκ₂ : 2*s-1 = 2*κ := by dsimp [κ]; ring
  rw [hSqrt,hκ₂]
  dsimp only [c]
  have hRoot : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hRootPos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  let E := Real.exp (-κ * L)
  change (2 * Real.pi * Real.sqrt 2)⁻¹ *
    ((Real.pi / (Real.sqrt 2 * Real.sinh (L/2))) * (-E / -κ)) =
      E / ((2 * κ) * (2 * Real.sinh (L/2)))
  field_simp [Real.pi_ne_zero,hRootPos.ne',hκ.ne',hSinh.ne']
  rw [hRoot]

end WP.V5.Spectral.SchulzeExact
