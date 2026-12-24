import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingRadialReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedRadialCutoffAdjoint

/-! The physical transition kernel exactly moves the closed-model
commutator derivative from the test to the actual periodized Green row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The negative radial commutator applied to an original smooth model
profile equals integration by the actual separated cutoff row. -/
theorem literal_pinching_separated_commutator_integral
    (z : ℂ) (ell A A₁ B b v : ℝ) (hz : 1/2 < z.re) (he : 0 ≤ ell)
    (hb : b ≤ B) (hb₁ : ell = 0 → b ≤ 1)
    (J κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hκK : HasCompactSupport (deriv κ)) (hκBand : tsupport (deriv κ) ⊆ Icc A A₁)
    (hSep : (if ell = 0 then max (2*b) 0 else max b 0) < A)
    (ξ : ℝ → ℂ) (hξ : ContDiff ℝ 1 ξ)
    (hξV : tsupport ξ ⊆ Ioi (if ell = 0 then max (2*b) 0 else max b 0))
    (hξOne : ∀ a ∈ Icc A A₁, ξ =ᶠ[𝓝 a] fun _ => (1 : ℂ))
    (u : ℝ → ℝ → ℂ) (hu : ∀ t, ContDiff ℝ 1 (fun a => u a t)) :
    let β (a : ℝ) := (ell^2+a^2)*deriv κ a
    let K (a t : ℝ) := pinchingSeparatedGreenRow z ell a b (t-v)
    let J₀ := (J b : ℂ)
    Integrable (fun p : ℝ × ℝ => K p.1 p.2 *
      physicalRadialCutoffDifferential β (fun a => u a p.2) p.1) literalPinchingFullArea →
    Integrable (fun p : ℝ × ℝ =>
      physicalRadialCutoffDifferential β (fun a => K a p.2) p.1 * u p.1 p.2)
      literalPinchingFullArea →
    (∫ y : ℝ × ℝ, literalPinchingCutoffKernel z ell A A₁ B J (deriv κ) (deriv (deriv κ))
      ((b,v),y) * u y.1 y.2 ∂literalPinchingBandArea A A₁) =
      -J₀*(∫ y : ℝ × ℝ, K y.1 y.2 *
        physicalRadialCutoffDifferential β (fun a => u a y.2) y.1 ∂literalPinchingFullArea) := by
  dsimp only
  let C := (if ell = 0 then max (2*b) 0 else max b 0)
  let V := Ioi C
  let β (a : ℝ) := (ell^2+a^2)*deriv κ a
  let K (a t : ℝ) := pinchingSeparatedGreenRow z ell a b (t-v)
  let dν := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  let J₀ := (J b : ℂ)
  intro hI hD
  have hκ' : ContDiff ℝ 1 (deriv κ) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hκ
    exact hκ.2.2
  have hβ : ContDiff ℝ 1 β := by
    have hP : ContDiff ℝ 1 (fun a : ℝ => ell^2+a^2) := by fun_prop
    exact hP.mul hκ'
  have hβK : HasCompactSupport β := hκK.mul_left
  have hSupp : tsupport β ⊆ Icc A A₁ :=
    (tsupport_mul_subset_right (f := fun a : ℝ => ell^2+a^2) (g := deriv κ)).trans hκBand
  have hRead (a : ℝ) (ha : a ∈ Icc A A₁) (t : ℝ) :
      deriv (fun x => K x t) a = pinchingSeparatedNormalRow z ell a b (t-v) :=
    ((actual_separated_pinching_radial_C1 z ell b (t-v) hz he hb₁).2 a (hSep.trans_le ha.1)).deriv
  have hReg (t : ℝ) : ContDiffOn ℝ 1 (fun a => K a t) V :=
    (actual_separated_pinching_radial_C1 z ell b (t-v) hz he hb₁).1
  have hIntegral := separated_physical_radial_green_product dν β hβ hβK V isOpen_Ioi ξ hξ hξV
    (fun a ha => hξOne a (hSupp ha)) u K hu hReg hI hD
  let S := Icc A A₁ ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hNu : (literalPinchingFullArea).restrict S = literalPinchingBandArea A A₁ := by
    change ((volume : Measure ℝ).prod dν).restrict (Icc A A₁ ×ˢ univ) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  let F (y : ℝ × ℝ) := physicalRadialCutoffDifferential β (fun a => K a y.2) y.1 * u y.1 y.2
  have hBand (y : ℝ × ℝ) (hy : y ∈ S) :
      literalPinchingCutoffKernel z ell A A₁ B J (deriv κ) (deriv (deriv κ)) ((b,v),y) * u y.1 y.2 =
        J₀*F y := by
    have hP : HasDerivAt (fun a : ℝ => ell^2+a^2) (2*y.1) y.1 := by
      convert (hasDerivAt_pow 2 y.1).const_add (ell^2) using 1
      norm_num
    have hβ' : deriv β y.1 = 2*y.1*deriv κ y.1+(ell^2+y.1^2)*deriv (deriv κ) y.1 :=
      (hP.mul (hκ'.differentiable (by norm_num) y.1).hasDerivAt).deriv
    simp only [literalPinchingCutoffKernel,literalPinchingBandRows,ite_eq_left (show y.1 ∈ Icc A A₁ ∧ b ≤ B
      from ⟨hy.1,hb⟩),F,physicalRadialCutoffDifferential,J₀,hβ',hRead _ hy.1,K,mul_assoc]
    rfl
  have hOut (y : ℝ × ℝ) (hy : y ∉ S) : F y = 0 := by
    have hS' : y.1 ∉ tsupport β := fun h => hy ⟨hSupp h,mem_univ _⟩
    have h0 : β y.1 = 0 := image_eq_zero_of_notMem_tsupport hS'
    have h0' : deriv β y.1 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hS' (tsupport_deriv_subset h))
    simp only [F,physicalRadialCutoffDifferential,h0,h0',Complex.ofReal_zero,zero_mul,mul_zero,zero_add]
  have hEq : (∫ y, F y ∂literalPinchingBandArea A A₁) = ∫ y, F y ∂literalPinchingFullArea := by
    rw [← hNu,← integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases h : y ∈ S
      · simp [h]
      · simp [h,hOut y h]
  calc
    _ = ∫ y, J₀*F y ∂literalPinchingBandArea A A₁ := by
      apply integral_congr_ae
      rw [← hNu]
      filter_upwards [ae_restrict_mem hS] with y hy
      exact hBand y hy
    _ = J₀ * (∫ y, F y ∂literalPinchingFullArea) := by rw [integral_const_mul,hEq]
    _ = _ := by
      have hF : (∫ y, F y ∂literalPinchingFullArea) = -(∫ y, K y.1 y.2 *
          physicalRadialCutoffDifferential β (fun a => u a y.2) y.1 ∂literalPinchingFullArea) := by
        change (∫ y, F y ∂((volume : Measure ℝ).prod dν)) =
          -(∫ y, K y.1 y.2 * physicalRadialCutoffDifferential β
            (fun a => u a y.2) y.1 ∂((volume : Measure ℝ).prod dν))
        rw [hIntegral,neg_neg]
      rw [hF,mul_neg,neg_mul]

end WP.V5.Spectral.SchulzeExact
