import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyDensityIdentity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedTraceOffSupport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceLimits

/-! Identification of both lower Cauchy traces in the original exterior charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual
open scoped Topology

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem exteriorAffinePoint_eq_chart (a ρ : ℝ) (upper : Bool) (w : ℂ) :
    kapaevExteriorAffinePoint a (if upper then 1 else -1) ρ w =
      actualExteriorHolomorphicChart a upper ((↑(a / 2) : ℂ) * w + ↑(a * ρ / 2)) := by
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hD : (a : ℂ) * kapaevAiryLeftHalfDirection (if upper then 1 else -1) ^ 2 =
      (↑(a / 2) : ℂ) * actualExteriorDirection upper := by
    cases upper <;> apply Complex.ext <;>
      norm_num [kapaevAiryLeftHalfDirection, actualExteriorDirection, pow_two, mul_re, mul_im, add_re,
        add_im, ofReal_div] <;> nlinarith only [congrArg (fun v : ℝ => a * v) hS]
  unfold kapaevExteriorAffinePoint actualExteriorHolomorphicChart
  push_cast at hD ⊢
  linear_combination ((ρ : ℂ) + w) * hD

private theorem exterior_chart_supportingLine (a : ℝ) (upper : Bool) (w : ℂ) :
    let z := actualExteriorHolomorphicChart a upper w
    Real.sqrt 3 * (z.re + 2 * a) + (if upper then z.im else -z.im) =
      (if upper then -4 else 4 : ℝ) * w.im := by
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  cases upper <;>
    norm_num [actualExteriorHolomorphicChart, actualExteriorDirection, mul_re, mul_im, sub_re,
      sub_im] <;> nlinarith only [congrArg (fun v : ℝ => v * w.im) hS]

private theorem exterior_chart_limit_geometry {a ρ q : ℝ} (h : KapaevMixedContourScale a ρ)
    (hq : a * ρ / 2 < q) (upper : Bool) :
    let p := actualExteriorHolomorphicChart a upper (q : ℂ)
    p.re < -2 * a ∧ (0 < if upper then p.im else -p.im) ∧ a * ρ < ‖p + 2 * (a : ℂ)‖ := by
  have hq₀ := (half_pos (mul_pos h.positiveScale h.positiveRadius)).trans hq
  let p := actualExteriorHolomorphicChart a upper (q : ℂ)
  have hp : p = (if upper then kapaevPhysicalUpperRay a q else kapaevPhysicalLowerRay a q) :=
    actualExteriorHolomorphicChart_real a q upper
  have hr : p.re = -2 * a - q := by
    rw [hp]
    cases upper <;> simp [kapaevPhysicalLowerRay, kapaevPhysicalUpperRay]
  have hi : p.im = (if upper then 1 else -1 : ℝ) * (Real.sqrt 3 * q) := by
    rw [hp]
    cases upper <;> simp [kapaevPhysicalLowerRay, kapaevPhysicalUpperRay]
  have hI : 0 < Real.sqrt 3 * q := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hq₀
  refine ⟨by linarith only [hr, hq₀], ?_, ?_⟩
  · cases upper <;> rw [hi] <;> simpa using hI
  · change a * ρ < ‖actualExteriorDirection upper * (q : ℂ) - 2 * (a : ℂ) + 2 * (a : ℂ)‖
    rw [sub_add_cancel, norm_mul, norm_actualExteriorDirection, norm_real, Real.norm_eq_abs,
      abs_of_pos hq₀]
    linarith only [hq]

/-- On the original exterior arms the model's lower traces recover the actual lower Lax branches. -/
theorem actualDividedFiveComponent_exterior_lowerTrace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (upper : Bool) (i j : Fin 2) :
    let f := actualDividedFiveComponentDensity h hx hZero i j
    let B := (kapaevFiveComponentBoundary h false f).1.1.2
    let U := if upper then B.1 else B.2
    ∀ᵐ s ∂rayMeasure,
      (1 : Mat2) i j + U s = actualDividedSaddleBranch a (-6 * (a : ℂ) ^ 2)
        (if upper then -1 else 3)
        (kapaevAiryScaledLeftRay a (if upper then 1 else -1) (ρ + s)) i j := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentDensity h hx hZero i j
  let ε : ℝ := if upper then 1 else -1
  let k : ℤ := if upper then -1 else 3
  let B := (kapaevFiveComponentBoundary h false f).1.1.2
  let T := if upper then B.1 else B.2
  change ∀ᵐ s ∂rayMeasure, (1 : Mat2) i j + T s =
    actualDividedSaddleBranch a x k (kapaevAiryScaledLeftRay a ε (ρ + s)) i j
  have hTrace : ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂rayMeasure, Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
        (kapaevExteriorNormalPoint a ε ρ s (y n) false)) atTop (𝓝 (T s)) := by
    cases upper
    · exact exists_seq_kapaevFiveComponentCauchy_leftNegative_trace h false f
    · exact exists_seq_kapaevFiveComponentCauchy_leftPositive_trace h false f
  obtain ⟨y, hy, hTrace⟩ := hTrace
  filter_upwards [hTrace, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
    with s hsTrace hs
  let q := actualExteriorRadius a ρ s
  let p := actualExteriorHolomorphicChart a upper (q : ℂ)
  let W n := (↑(a / 2) : ℂ) * ((s : ℂ) - (y n : ℂ) * I) + ↑(a * ρ / 2)
  let Z n := kapaevExteriorNormalPoint a ε ρ s (y n) false
  have hq : a * ρ / 2 < q := by
    unfold q actualExteriorRadius
    have hb : 0 < a / 2 := by have := h.positiveScale; positivity
    linarith only [mul_pos hb hs]
  have hp : kapaevAiryScaledLeftRay a ε (ρ + s) = p := actualExteriorScaledChart_eq a ρ upper s
  have hZW (n : ℕ) : Z n = actualExteriorHolomorphicChart a upper (W n) :=
    exteriorAffinePoint_eq_chart a ρ upper _
  have hZ : Tendsto Z atTop (𝓝 p) := by
    rw [← hp]
    exact (tendsto_exteriorNormalPoint_at_zero a ε ρ s false).comp
      (hy.mono_right nhdsWithin_le_nhds)
  have hW : Tendsto W atTop (𝓝 (q : ℂ)) := by
    have hC : Continuous (fun t : ℝ => (↑(a / 2) : ℂ) * ((s : ℂ) - (t : ℂ) * I) +
        ↑(a * ρ / 2)) := by fun_prop
    have h0 : (↑(a / 2) : ℂ) * ((s : ℂ) - (0 : ℂ) * I) + ↑(a * ρ / 2) = (q : ℂ) := by
      simp [q, actualExteriorRadius]
    simpa only [ofReal_zero, h0, W, Function.comp_def] using hC.continuousAt.tendsto.comp
      (hy.mono_right nhdsWithin_le_nhds)
  have hWim : ∀ᶠ n in atTop, (W n).im < 0 := by
    filter_upwards [hy.eventually self_mem_nhdsWithin] with n hn
    change 0 < y n at hn
    have hb : 0 < a / 2 := by have := h.positiveScale; positivity
    simpa [W, mul_im, add_im, sub_im, ← neg_mul] using neg_neg_of_pos (mul_pos hb hn)
  have ⟨hRe₀, hIm₀, hR₀⟩ := exterior_chart_limit_geometry h hq upper
  let sign (z : ℂ) := if upper then z.im else -z.im
  have hSign : Continuous sign := by cases upper <;> simp [sign] <;> fun_prop
  have hNorm : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) := by fun_prop
  have hOff : ∀ᶠ n in atTop, Z n ∈ actualDividedOffSupport a ρ := by
    filter_upwards [hWim,
      ((continuous_re.continuousAt.tendsto).comp hZ).eventually (Iio_mem_nhds hRe₀),
      (hSign.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hIm₀),
      (hNorm.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hR₀)] with n hw hre hi hr
    change (Z n).re < -2 * a at hre
    change 0 < sign (Z n) at hi
    change a * ρ < ‖Z n + 2 * (a : ℂ)‖ at hr
    have hN : Z n ∉ range (saddleContour a) := by
      rintro ⟨t, he⟩
      have ht := saddleContour_re_lower h.positiveScale t
      rw [he] at ht
      linarith only [hre, ht, h.positiveScale]
    have hNeg := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
      (show (Z n).re + 2 * a < 0 by linarith only [hre])
    have hLin := exterior_chart_supportingLine a upper (W n)
    rw [← hZW n] at hLin
    refine mem_actualDividedOffSupport_of_conditions hN ?_ ?_ ?_ (ne_of_gt hr)
    · cases upper <;> simp [sign] at hi ⊢ <;> linarith only [hi]
    · cases upper <;> simp [sign] at hi hLin <;> linarith only [hNeg, hi, hLin, hw]
    · cases upper <;> simp [sign] at hi hLin <;> linarith only [hNeg, hi, hLin, hw]
  have hSlit : p + 2 * (a : ℂ) ∈ slitPlane := by
    right
    norm_num [add_im, mul_im]
    cases upper <;> simp at hIm₀ <;> linarith only [hIm₀]
  have hB := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
    (actualDividedSaddleBranch_analyticAt hx k hSlit) i) j
  have hSides := hW.eventually (eventually_actualDividedExterior_eq_holomorphic_sides h hq x upper)
  have hEq : ∀ᶠ n in atTop, (1 : Mat2) i j + kapaevFiveComponentCauchy a ρ f (Z n) =
      actualDividedSaddleBranch a x k (Z n) i j := by
    filter_upwards [hOff, hSides, hWim] with n ho hb hw
    exact (eq_actualDividedCorrection_identity_add_density h hx hZero i j ho).symm.trans
      (congrArg (fun M : Mat2 => M i j) ((hZW n).symm ▸ hb.2 hw))
  rw [hp]
  exact tendsto_nhds_unique ((tendsto_const_nhds.add hsTrace).congr' hEq)
    (hB.continuousAt.tendsto.comp hZ)

end WP.Analysis.PainleveKapaevSaddleActual
