import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleBranches
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalHalfLineCauchySubtraction

/-! The full finite positive component removes the analytic jump of the original divided frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

theorem eventually_actualDividedPositiveSegment_eq_sides {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) (hL : a*ρ - 2*a < q) (hR : q < a) (x : ℂ) :
    ∀ᶠ z in 𝓝 (q : ℂ),
      (0 < z.im → actualKapaevDeformedCorrection a ρ x z = actualDividedSaddleBranch a x (-1) z) ∧
      (z.im < 0 → actualKapaevDeformedCorrection a ρ x z = actualDividedSaddleBranch a x 2 z) := by
  have ha := h.positiveScale
  have hρ := h.positiveRadius
  have hBounds : ∀ᶠ z in 𝓝 (q : ℂ), a * ρ - 2 * a < z.re ∧ z.re < a := by
    exact (continuous_re.continuousAt.eventually_const_lt (by simpa using hL : a * ρ - 2 * a < (q:ℂ).re)).and
      (continuous_re.continuousAt.eventually_lt_const (by simpa using hR : (q:ℂ).re < a))
  filter_upwards [hBounds] with z hz
  have hN : a*ρ < ‖z+2*(a : ℂ)‖ := by
    have hRe := re_le_norm (z+2*(a : ℂ))
    simp only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at hRe
    norm_num at hRe
    linarith [hz.1]
  have hS : z ∈ saddleMinusSide a := fun t _ => hz.2.trans_le (saddleContour_re_lower ha t)
  have hX : 0 < Real.sqrt 3*(z.re+2*a) := by
    apply mul_pos (Real.sqrt_pos.mpr (by norm_num))
    linarith [hz.1,mul_pos ha hρ]
  have hCore (j : Fin 5) (hj : z ∈ kapaevDeformedSpectralSector a j) :
      actualKapaevDeformedCorrection a ρ x z = actualDividedSaddleBranch a x (kapaevDeformedFrameIndex j) z := by
    rw [actualKapaevDeformedCorrection,actualDividedSaddleBranch,kapaevFiveComponentParametrix_eq_bare hN.le,
      actualDeformedSpectralFrame_eq ha x hj]
  constructor
  · intro hUp
    exact hCore 1 (show z ∈ saddleMinusSide a ∩ {w | 0 < w.im ∧ 0 < Real.sqrt 3*(w.re+2*a)+w.im} from
      ⟨hS,hUp,by linarith⟩)
  · intro hDown
    exact hCore 4 (show z ∈ saddleMinusSide a ∩ {w | w.im < 0 ∧ 0 < Real.sqrt 3*(w.re+2*a)-w.im} from
      ⟨hS,hDown,by linarith⟩)

/-- The original whole positive real component, with its physical orientation and endpoints. -/
def actualDividedPositiveSegmentCauchy (a ρ : ℝ) (x : ℂ) (i j : Fin 2) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in Icc (a * ρ - 2 * a) a,
    (actualDividedSaddleBranch a x (-1) (t : ℂ) i j - actualDividedSaddleBranch a x 2 (t : ℂ) i j) /
      ((t : ℂ) - z)

/-- Every interior nonjunction point of the original positive real component has a holomorphic
subtraction germ after the full physical integral is removed from the original divided frame. -/
theorem actual_divided_positive_segment_ambient_subtraction_germ {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hL : a * ρ - 2 * a < q) (hR : q < a) (i j : Fin 2) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (q : ℂ) ∧ ∀ᶠ z in 𝓝 (q : ℂ), z.im ≠ 0 →
      actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedPositiveSegmentCauchy a ρ x i j z = E z := by
  classical
  let l := a * ρ - 2 * a
  let S := Icc l a
  let A (w : ℂ) := actualDividedSaddleBranch a x (-1) w i j
  let B (w : ℂ) := actualDividedSaddleBranch a x 2 w i j
  let g (t : ℝ) := A (t : ℂ) - B (t : ℂ)
  let f := S.indicator g
  have hS : MeasurableSet S := measurableSet_Icc
  have hPos : 0 < a*ρ := mul_pos h.positiveScale h.positiveRadius
  have hSlit (t : ℝ) (ht : l ≤ t) : (t : ℂ)+2*(a : ℂ) ∈ slitPlane := by
    left
    simp [add_re,mul_re]
    dsimp [l] at ht
    linarith
  have hBranches (k : ℤ) (t : ℝ) (ht : l ≤ t) : AnalyticAt ℂ
      (fun w => actualDividedSaddleBranch a x k w i j) (t : ℂ) :=
    analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx k (hSlit t ht)) i) j
  have hCont (k : ℤ) :
      ContinuousOn (fun t : ℝ => actualDividedSaddleBranch a x k (t : ℂ) i j) S := by
    intro t ht
    exact ((hBranches k t ht.1).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hInt : IntegrableOn g S := ((hCont (-1)).sub (hCont 2)).integrableOn_compact isCompact_Icc
  have hf : IntegrableOn f (Ici l) := by
    apply (integrable_indicator_iff hS).mpr
    change Integrable g (((volume : Measure ℝ).restrict (Ici l)).restrict S)
    rw [Measure.restrict_restrict_of_subset Icc_subset_Ici_self]
    exact hInt
  have hTrace : ∀ᶠ t : ℝ in 𝓝 q, f t = A (t : ℂ) - B (t : ℂ) := by
    filter_upwards [Ioo_mem_nhds hL hR] with t ht
    exact indicator_of_mem (Ioo_subset_Icc_self ht) _
  obtain ⟨E,hE,hEq⟩ := halfLine_cauchy_subtraction_germ hL (hBranches (-1) q hL.le)
    (hBranches 2 q hL.le) hf hTrace
  have hCeq (z : ℂ) : (2*(Real.pi : ℂ)*I)⁻¹ * ∫ t in Ici l, f t / ((t : ℂ)-z) =
      actualDividedPositiveSegmentCauchy a ρ x i j z := by
    have hFun : (fun t : ℝ => f t / ((t : ℂ)-z)) =
        S.indicator (fun t : ℝ => g t / ((t : ℂ)-z)) := by
      funext t
      by_cases ht : t ∈ S <;> simp [f,indicator_of_mem,indicator_of_notMem,ht]
    rw [hFun,integral_indicator hS,Measure.restrict_restrict_of_subset Icc_subset_Ici_self]
    rfl
  have hSides := eventually_actualDividedPositiveSegment_eq_sides h hL hR x
  refine ⟨E,hE,?_⟩
  filter_upwards [hSides,hEq] with z hz he hi
  rcases lt_or_gt_of_ne hi with hn | hp
  · rw [hz.2 hn,←hCeq z]
    exact he.2 hn
  · rw [hz.1 hp,←hCeq z]
    exact he.1 hp

end WP.Analysis.PainleveKapaevSaddleActual
