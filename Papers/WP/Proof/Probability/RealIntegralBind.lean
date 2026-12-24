import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Bochner integration against a measurable bind, without a pointwise
uniform bound on the fibre masses. The finite total integral supplies L¹. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.Probability

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

private theorem integral_bind_nonnegative {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (κ : X → Measure Y) (hκ : Measurable κ)
    (f : Y → ℝ) (hsm : StronglyMeasurable f) (h0 : ∀ y, 0 ≤ f y)
    (hf : Integrable f (m.bind κ)) (hκf : ∀ X, Integrable f (κ X)) :
    Integrable (fun X => ∫ y, f y ∂κ X) m ∧
      (∫ y, f y ∂m.bind κ) = ∫ X, ∫ y, f y ∂κ X ∂m := by
  let K : Kernel X Y := ⟨κ,hκ⟩
  have hm : StronglyMeasurable (fun X => ∫ y, f y ∂κ X) := hsm.integral_kernel (κ:=K)
  have hN (X : X) : 0 ≤ ∫ y, f y ∂κ X := integral_nonneg h0
  have hEquiv : ∀ X, ‖(∫ y, f y ∂κ X)‖ₑ = ∫⁻ y, ENNReal.ofReal (f y) ∂κ X := by
    intro X
    rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hN X)]
    exact ofReal_integral_eq_lintegral_ofReal (hκf X) (ae_of_all _ h0)
  have hBound : (∫⁻ y, ENNReal.ofReal (f y) ∂m.bind κ) < ⊤ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ h0)]
    exact ENNReal.ofReal_lt_top
  have hBind : (∫⁻ y, ENNReal.ofReal (f y) ∂m.bind κ) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f y) ∂κ x ∂m := by
    simpa only [Function.comp_def] using
      (Measure.lintegral_bind (m:=m) hκ.aemeasurable (ENNReal.measurable_ofReal.comp hsm.measurable).aemeasurable)
  have hI : Integrable (fun X => ∫ y, f y ∂κ X) m := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp_rw [hEquiv]
    rw [hBind] at hBound
    exact hBound
  refine ⟨hI,?_⟩
  have hp := ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ h0)
  have hq := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hN)
  rw [hBind] at hp
  have hInner (x : X) : ENNReal.ofReal (∫ y, f y ∂κ x) = ∫⁻ y, ENNReal.ofReal (f y) ∂κ x :=
    ofReal_integral_eq_lintegral_ofReal (hκf x) (ae_of_all _ h0)
  simp_rw [hInner] at hq
  have he := congrArg ENNReal.toReal (hp.trans hq.symm)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg h0),ENNReal.toReal_ofReal (integral_nonneg hN)] using he

/-- A strongly measurable real test integrable for the bind and each
fibre satisfies the ordinary iterated integration identity. -/
theorem real_integral_bind_of_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (κ : X → Measure Y) (hκ : Measurable κ)
    (f : Y → ℝ) (hsm : StronglyMeasurable f)
    (hf : Integrable f (m.bind κ)) (hκf : ∀ X, Integrable f (κ X)) :
    Integrable (fun X => ∫ y, f y ∂κ X) m ∧
      (∫ y, f y ∂m.bind κ) = ∫ X, ∫ y, f y ∂κ X ∂m := by
  let fPos (y : Y) := max (f y) 0
  let fNeg (y : Y) := max (-f y) 0
  have hmPos : StronglyMeasurable fPos := (hsm.measurable.max measurable_const).stronglyMeasurable
  have hmNeg : StronglyMeasurable fNeg := (hsm.measurable.neg.max measurable_const).stronglyMeasurable
  have hp (ν : Measure Y) (hν : Integrable f ν) : Integrable fPos ν :=
    hν.norm.mono' hmPos.aestronglyMeasurable (ae_of_all _ (fun y => by
      change ‖fPos y‖ ≤ ‖f y‖
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)))
  have hn (ν : Measure Y) (hν : Integrable f ν) : Integrable fNeg ν :=
    hν.norm.mono' hmNeg.aestronglyMeasurable (ae_of_all _ (fun y => by
      change ‖fNeg y‖ ≤ ‖f y‖
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)))
  obtain ⟨hP,heP⟩ := integral_bind_nonnegative m κ hκ fPos hmPos (fun _ => le_max_right _ _)
    (hp _ hf) (fun x => hp _ (hκf x))
  obtain ⟨hN,heN⟩ := integral_bind_nonnegative m κ hκ fNeg hmNeg (fun _ => le_max_right _ _)
    (hn _ hf) (fun x => hn _ (hκf x))
  have he (ν : Measure Y) (hν : Integrable f ν) : (∫ y, f y ∂ν) =
      (∫ y, fPos y ∂ν)-(∫ y, fNeg y ∂ν) := by
    rw [←integral_sub (hp ν hν) (hn ν hν)]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => (max_zero_sub_max_neg_zero_eq_self (f y)).symm)
  have heF (x : X) := he (κ x) (hκf x)
  simp_rw [heF]
  refine ⟨hP.sub hN,?_⟩
  rw [he _ hf,heP,heN,integral_sub hP hN]

end WP.Probability
