import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The last implication of BC Proposition 40 from the two uniform
mark laws. Continuity upgrades equality at two random marks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC

private theorem original_unit_interval_volume_open_positive :
    Measure.IsOpenPosMeasure (volume : Measure I) := by
  constructor
  intro U hU hNonempty
  obtain ⟨a,b,hab,hSub⟩ := hU.exists_Ioo_subset hNonempty
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hW : 0 < (volume : Measure I) (Ico c b) := by
    rw [unitInterval.volume_Ico,ENNReal.ofReal_pos]
    exact sub_pos.mpr hcb
  exact (hW.trans_le (measure_mono fun _ hx => hSub ⟨hac.trans_le hx.1,hx.2⟩)).ne'

/-- If the dominated limiting proxy and Brownian chain kernel have the
same law at two independent uniform times, their continuous kernels
coincide almost surely. The bounded transform avoids moment assumptions. -/
theorem ae_original_ordinary_proxy_eq_of_uniform_mark_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D B : Ω → C(I×I,ℝ))
    (hD : Measurable (fun x : Ω×(I×I) => D x.1 x.2))
    (hB : Measurable (fun x : Ω×(I×I) => B x.1 x.2))
    (hNonneg : ∀ᵐ w ∂P, ∀ s t : I, 0 ≤ D w (s,t))
    (hDom : ∀ᵐ w ∂P, ∀ s t : I, D w (s,t) ≤ B w (s,t))
    (hLaw : IdentDistrib (fun x : Ω×(I×I) => D x.1 x.2) (fun x => B x.1 x.2)
      (P.prod volume) (P.prod volume)) : ∀ᵐ w ∂P, D w = B w := by
  let Q := P.prod (volume : Measure (I×I))
  let φ (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
  have hφInj : Function.Injective φ := by
    intro x y h
    have hh : Real.exp (-x) = Real.exp (-y) := by
      simpa only [φ,ENNReal.toReal_ofReal (Real.exp_pos _).le] using congrArg ENNReal.toReal h
    exact neg_injective (Real.exp_injective hh)
  let f (x : Ω×(I×I)) := φ (D x.1 x.2)
  let g (x : Ω×(I×I)) := φ (B x.1 x.2)
  have hLE : g ≤ᵐ[Q] f := by
    have hAE : ∀ᵐ x ∂Q, D x.1 x.2 ≤ B x.1 x.2 :=
      (ae_prod_iff_ae_ae (measurableSet_le hD hB)).mpr (hDom.mono fun _ hw =>
        Eventually.of_forall fun x => hw x.1 x.2)
    filter_upwards [hAE] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
  have hNonnegQ : ∀ᵐ x ∂Q, 0 ≤ D x.1 x.2 :=
    (ae_prod_iff_ae_ae (measurableSet_le measurable_const hD)).mpr (hNonneg.mono fun _ hw =>
      Eventually.of_forall fun x => hw x.1 x.2)
  have hF : ∀ᵐ x ∂Q, f x ≤ 1 := by
    filter_upwards [hNonnegQ] with x hx
    have he : Real.exp (-D x.1 x.2) ≤ 1 := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
    change ENNReal.ofReal (Real.exp (-D x.1 x.2)) ≤ 1
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
  have hG : ∫⁻ x, g x ∂Q ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
    calc
      ∫⁻ x, g x ∂Q ≤ ∫⁻ _ : Ω×(I×I), (1:ℝ≥0∞) ∂Q := lintegral_mono_ae (hLE.trans hF)
      _ = 1 := by simp
  have hInt : ∫⁻ x, f x ∂Q = ∫⁻ x, g x ∂Q := (hLaw.comp hφ).lintegral_eq
  have hEq := ae_eq_of_ae_le_of_lintegral_le hLE hG (hφ.comp hD).aemeasurable hInt.le
  have hEqReal : ∀ᵐ x ∂Q, D x.1 x.2 = B x.1 x.2 := hEq.mono fun _ hx => hφInj hx.symm
  let : Measure.IsOpenPosMeasure (volume : Measure I) := original_unit_interval_volume_open_positive
  filter_upwards [ae_ae_of_ae_prod hEqReal] with w hw
  have hFun : (⇑(D w)) = ⇑(B w) :=
    (Continuous.ae_eq_iff_eq (μ:=volume) (D w).continuous (B w).continuous).mp hw
  exact ContinuousMap.coe_injective hFun

end WP.V5.Brownian.BC
