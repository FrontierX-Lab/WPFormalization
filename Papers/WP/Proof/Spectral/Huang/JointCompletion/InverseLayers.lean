import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The inverse first moment of a length density on a bounded interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.AllGenusShort

open Set MeasureTheory Filter
open scoped ENNReal Interval

private lemma inverse_interval {x d : ℝ} (hx : 0 < x) (hxd : x ≤ d) :
    ENNReal.ofReal (1 / x) = ENNReal.ofReal d⁻¹ +
      ∫⁻ s in Icc (0 : ℝ) d, (Ici x).indicator (fun s => ENNReal.ofReal (s ^ 2)⁻¹) s := by
  have he : Ici x ∩ Icc 0 d = Icc x d := by
    ext y
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.le.trans h.1, h.2⟩⟩
  have hcont : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Icc x d) := by
    exact (continuousOn_id.pow 2).inv₀ (fun y hy => pow_ne_zero _ (hx.trans_le hy.1).ne')
  have hi : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Icc x d) volume :=
    hcont.integrableOn_Icc
  have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc x d)]
      (fun s : ℝ => (s ^ 2)⁻¹) := ae_of_all _ fun _ => inv_nonneg.mpr (sq_nonneg _)
  have heq : (∫ s in Icc x d, (s ^ 2)⁻¹) = x⁻¹ - d⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxd]
    have hn : (0 : ℝ) ∉ [[x, d]] := by
      rw [uIcc_of_le hxd]
      exact fun h => hx.not_ge h.1
    have hz := integral_zpow (a := x) (b := d) (n := (-2 : ℤ))
      (Or.inr ⟨by norm_num, hn⟩)
    norm_num at hz ⊢
    linarith
  rw [setLIntegral_indicator measurableSet_Ici, he,
    ← ofReal_integral_eq_lintegral_ofReal hi hpos, heq,
    ← ENNReal.ofReal_add (inv_nonneg.mpr (hx.le.trans hxd))
      (sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hx hxd))]
  congr 1
  rw [one_div]
  ring

/-- Tonelli on the triangle of positive lengths. No continuity of the density is needed. -/
theorem inverse_length_layers (d : ℝ) (R : ℝ → ℝ≥0∞) (hm : Measurable R) :
    (∫⁻ x in Icc 0 d, ENNReal.ofReal (1 / x) * R x) =
      ENNReal.ofReal d⁻¹ * (∫⁻ x in Icc 0 d, R x) +
        ∫⁻ s in Icc 0 d, ENNReal.ofReal (s ^ 2)⁻¹ * (∫⁻ x in Icc 0 s, R x) := by
  let f (s : ℝ) := ENNReal.ofReal (s ^ 2)⁻¹
  let F (x s : ℝ) := (Ici x).indicator f s * R x
  have hfm : Measurable f := by unfold f; fun_prop
  have hF : Measurable (Function.uncurry F) := by
    have he : Function.uncurry F =
        fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
          (fun q => f q.2) p * R p.1 := by
      funext p
      simp only [F, Function.uncurry, indicator, mem_Ici, mem_ofPred_eq]
    rw [he]
    exact ((hfm.comp measurable_snd).indicator
      (measurableSet_le measurable_fst measurable_snd)).mul (hm.comp measurable_fst)
  calc
    _ = ∫⁻ x in Icc 0 d, ENNReal.ofReal d⁻¹ * R x + ∫⁻ s in Icc 0 d, F x s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with x hx hx0
      rw [inverse_interval (hx.1.lt_of_ne (Ne.symm hx0)) hx.2, add_mul]
      exact congrArg (_ + ·) (lintegral_mul_const (R x)
        (hfm.indicator measurableSet_Ici)).symm
    _ = ENNReal.ofReal d⁻¹ * (∫⁻ x in Icc 0 d, R x) +
        ∫⁻ s in Icc 0 d, ∫⁻ x in Icc 0 d, F x s := by
      rw [lintegral_add_left (f := fun x => ENNReal.ofReal d⁻¹ * R x) (measurable_const.mul hm),
        lintegral_const_mul _ hm,
        lintegral_lintegral_swap hF.aemeasurable]
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
      have he : (fun x => F x s) = fun x => f s * (Iic s).indicator R x := by
        funext x
        by_cases h : x ≤ s <;> simp [F, indicator, h]
      have hset : Iic s ∩ Icc 0 d = Icc 0 s := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
      rw [he, lintegral_const_mul _ (hm.indicator measurableSet_Iic),
        setLIntegral_indicator measurableSet_Iic, hset]

/-- Convert the unsigned identity to real expectations, with no atom at zero. -/
theorem inverse_length_expectation {d : ℝ} (hd : 0 ≤ d)
    (R : ℝ → ℝ≥0∞) (hm : Measurable R)
    (C : ℝ → ℝ) (Z : ℝ) (hZ : 0 ≤ Z) (hC : ∀ s ∈ Icc 0 d, 0 ≤ C s)
    (hcount : ∀ s ∈ Icc 0 d, ENNReal.ofReal (C s) = ∫⁻ x in Icc 0 s, R x)
    (hinv : ENNReal.ofReal Z = ∫⁻ x in Icc 0 d, ENNReal.ofReal (1 / x) * R x) :
    Z = d⁻¹ * C d + ∫ s in Icc 0 d, (s ^ 2)⁻¹ * C s := by
  let F (s : ℝ) := ∫⁻ x in Icc 0 s, R x
  let f (s : ℝ) := ENNReal.ofReal (s ^ 2)⁻¹ * F s
  have hmono : Monotone F := fun _ _ h => lintegral_mono_set (Icc_subset_Icc_right h)
  have hfm : Measurable f := by
    exact (show Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 2)⁻¹) by fun_prop).mul hmono.measurable
  have he : ENNReal.ofReal Z = ENNReal.ofReal d⁻¹ * F d + ∫⁻ s in Icc 0 d, f s :=
    hinv.trans (inverse_length_layers d R hm)
  have hfinite : ENNReal.ofReal d⁻¹ * F d + (∫⁻ s in Icc 0 d, f s) ≠ ⊤ :=
    he.symm.trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.add_ne_top] at hfinite
  have hfi : (∫⁻ s in Icc 0 d, f s) < ⊤ := lt_top_iff_ne_top.mpr hfinite.2
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal hZ, ENNReal.toReal_add hfinite.1 hfinite.2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd),
    show F d = ENNReal.ofReal (C d) from (hcount d ⟨hd, le_rfl⟩).symm,
    ENNReal.toReal_ofReal (hC d ⟨hd, le_rfl⟩),
    ← integral_toReal hfm.aemeasurable (ae_lt_top hfm hfi.ne)] at ht
  apply ht.trans
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
  dsimp [f]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),
    show F s = ENNReal.ofReal (C s) from (hcount s hs).symm, ENNReal.toReal_ofReal (hC s hs)]

end WP.V5.Spectral.AllGenusShort
