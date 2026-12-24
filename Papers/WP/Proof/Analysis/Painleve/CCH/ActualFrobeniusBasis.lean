import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSmallPeriodLaurent
import Mathlib.Analysis.Complex.HasPrimitives

/-! A normalized actual Frobenius pair, built from the same small integral period. -/
noncomputable section
namespace WP.Analysis.PainleveActualFrobenius
open Complex Set Filter Metric PainleveNativeSmallCircle PainleveNativePeriodBasis
open PainleveNativeLowerContour
open scoped Topology

lemma actualResidual_exists_primitive : ∃ G : ℂ → ℂ, G 0 = 0 ∧
    ∀ s ∈ ball (0 : ℂ) actualFrobeniusRadius, HasDerivAt G (actualLaurentResidual s) s :=
  actualLaurentResidual_analytic.differentiableOn.isExactOn_ball.with_val_at 0 0

def actualResidualPrimitive : ℂ → ℂ := actualResidual_exists_primitive.choose
lemma actualResidualPrimitive_zero : actualResidualPrimitive 0 = 0 :=
  actualResidual_exists_primitive.choose_spec.1
lemma actualResidualPrimitive_hasDerivAt {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) actualFrobeniusRadius) :
    HasDerivAt actualResidualPrimitive (actualLaurentResidual s) s :=
  actualResidual_exists_primitive.choose_spec.2 s hs
lemma actualResidualPrimitive_analytic :
    AnalyticOnNhd ℂ actualResidualPrimitive (ball (0 : ℂ) actualFrobeniusRadius) := by
  have hd : DifferentiableOn ℂ actualResidualPrimitive
      (ball (0 : ℂ) actualFrobeniusRadius) := fun _ hs =>
    (actualResidualPrimitive_hasDerivAt hs).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball

def actualFrobeniusP (s : ℂ) : ℂ :=
  actualSmallFactor s - s * actualSmallFactor s * actualResidualPrimitive s

def actualFrobeniusF1 (s : ℂ) : ℂ := nativeSmallCirclePeriod s / frobeniusScale

def actualFrobeniusF0 (s : ℂ) : ℂ :=
  actualFrobeniusP s - (5 / 48) * actualFrobeniusF1 s * log s

def actualFrobeniusCoefficient (s : ℂ) : ℂ :=
  s⁻¹ - actualResidualPrimitive s - (5 / 48) * log s

def actualFrobeniusDomain : Set ℂ := {s | 0 < s.im ∧ ‖s‖ < actualFrobeniusRadius}

lemma actualFrobeniusDomain_open : IsOpen actualFrobeniusDomain := by
  have hh := (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
    (isOpen_ball : IsOpen (ball (0 : ℂ) actualFrobeniusRadius))
  convert hh using 1
  ext s
  simp only [actualFrobeniusDomain, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right]

lemma actualFrobenius_ball {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    s ∈ ball (0 : ℂ) actualFrobeniusRadius := by
  simpa only [mem_ball, dist_zero_right] using hs.2

lemma actualFrobenius_upper {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    s ∈ lowerContourDomain := ⟨hs.1, lt_of_lt_of_le hs.2 actualFrobeniusRadius_le⟩

lemma actualFrobenius_nonzero {s : ℂ} (hs : s ∈ actualFrobeniusDomain) : s ≠ 0 := by
  intro he
  have hi := hs.1
  rw [he, zero_im] at hi
  linarith

lemma actualFrobeniusP_analytic :
    AnalyticOnNhd ℂ actualFrobeniusP (ball (0 : ℂ) actualFrobeniusRadius) := by
  intro s hs
  have hk := actualSmallFactor_analytic s (actualFrobenius_mem hs)
  exact hk.sub ((analyticAt_id.mul hk).mul (actualResidualPrimitive_analytic s hs))

lemma actualFrobeniusF1_analytic :
    AnalyticOnNhd ℂ actualFrobeniusF1 smallCircleDomain := by
  intro s hs
  exact (nativeSmallCirclePeriod_analytic s hs).div_const

lemma actualFrobeniusF1_eq (s : ℂ) : actualFrobeniusF1 s = s * actualSmallFactor s := by
  unfold actualFrobeniusF1
  rw [actualSmallPeriod_factor]
  field_simp [frobeniusScale_ne_zero]

lemma actualFrobeniusP_zero : actualFrobeniusP 0 = 1 := by
  simp [actualFrobeniusP, actualSmallFactor_zero]

lemma actualFrobeniusP_deriv_zero : deriv actualFrobeniusP 0 = -5 / 96 := by
  have hk := (actualSmallFactor_analytic 0 smallCircleDomain_zero).differentiableAt.hasDerivAt
  have hg := actualResidualPrimitive_hasDerivAt (mem_ball_self actualFrobeniusRadius_pos)
  have hh := hk.sub (((hasDerivAt_id (0 : ℂ)).mul hk).mul hg)
  have hH : HasDerivAt actualFrobeniusP (-5 / 96) 0 := by
    convert hh using 1
    · rfl
    · simp only [Pi.mul_apply, id_eq, actualSmallFactor_zero, actualSmallFactor_deriv_zero,
        actualResidualPrimitive_zero, mul_zero, zero_mul, one_mul, add_zero, sub_zero]
  exact hH.deriv

lemma actualFrobeniusF1_zero : actualFrobeniusF1 0 = 0 := by
  simp [actualFrobeniusF1, nativeSmallCirclePeriod_zero]
lemma actualFrobeniusF1_deriv_zero : deriv actualFrobeniusF1 0 = 1 := by
  exact ((nativeSmallCirclePeriod_zero_hasDerivAt.div_const frobeniusScale).congr_deriv
    (div_self frobeniusScale_ne_zero)).deriv

lemma actualFrobeniusF0_analytic : AnalyticOnNhd ℂ actualFrobeniusF0 actualFrobeniusDomain := by
  intro s hs
  exact (actualFrobeniusP_analytic s (actualFrobenius_ball hs)).sub
    ((analyticAt_const.mul (actualFrobeniusF1_analytic s (actualFrobenius_upper hs).2)).mul
      (analyticAt_clog (Or.inr hs.1.ne')))

lemma actualFrobeniusF1_ne_zero {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    actualFrobeniusF1 s ≠ 0 := by
  rw [actualFrobeniusF1_eq]
  exact mul_ne_zero (actualFrobenius_nonzero hs) (actualSmallFactor_ne_zero hs.2)

lemma actualFrobeniusF0_factor {s : ℂ} (hs : s ≠ 0) :
    actualFrobeniusF0 s = actualFrobeniusF1 s * actualFrobeniusCoefficient s := by
  unfold actualFrobeniusF0 actualFrobeniusP actualFrobeniusCoefficient
  rw [actualFrobeniusF1_eq]
  field_simp [hs]

lemma actualFrobeniusCoefficient_hasDerivAt {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    HasDerivAt actualFrobeniusCoefficient (-(1 / actualFrobeniusF1 s ^ 2)) s := by
  have hz := actualFrobenius_nonzero hs
  have hk := actualSmallFactor_ne_zero hs.2
  have hh := ((hasDerivAt_inv hz).sub
    (actualResidualPrimitive_hasDerivAt (actualFrobenius_ball hs))).sub
      ((Complex.hasDerivAt_log (Or.inr hs.1.ne')).const_mul (5 / 48))
  convert hh using 1
  · rfl
  · have he := actualLaurentResidual_identity s
    rw [actualFrobeniusF1_eq]
    unfold actualInverseFactorSquare at he
    field_simp [hz, hk] at he ⊢
    linear_combination he

lemma actualFrobeniusF0_deriv {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    deriv actualFrobeniusF0 s =
      deriv actualFrobeniusF1 s * actualFrobeniusCoefficient s - 1 / actualFrobeniusF1 s := by
  have ha := actualFrobeniusF1_analytic s (actualFrobenius_upper hs).2
  have h1 := ha.differentiableAt.hasDerivAt
  have hh := h1.mul (actualFrobeniusCoefficient_hasDerivAt hs)
  have he : actualFrobeniusF0 =ᶠ[𝓝 s]
      fun z => actualFrobeniusF1 z * actualFrobeniusCoefficient z := by
    filter_upwards [isOpen_ne.mem_nhds (actualFrobenius_nonzero hs)] with z hz
    exact actualFrobeniusF0_factor hz
  rw [(hh.congr_of_eventuallyEq he).deriv]
  field_simp [actualFrobeniusF1_ne_zero hs]
  ring

lemma actualFrobeniusWronskian_one {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    actualFrobeniusF0 s * deriv actualFrobeniusF1 s -
      deriv actualFrobeniusF0 s * actualFrobeniusF1 s = 1 := by
  rw [actualFrobeniusF0_factor (actualFrobenius_nonzero hs), actualFrobeniusF0_deriv hs]
  field_simp [actualFrobeniusF1_ne_zero hs]
  ring

lemma actualFrobeniusF1_pf {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    deriv (deriv actualFrobeniusF1) s +
      (5 / (12 * s * (3 * s + 4))) * actualFrobeniusF1 s = 0 := by
  have h2 := (nativeSmallCirclePeriod_second_hasDerivAt (actualFrobenius_upper hs).2
    (actualFrobenius_nonzero hs)).div_const frobeniusScale
  have he : deriv actualFrobeniusF1 =ᶠ[𝓝 s]
      fun z => deriv nativeSmallCirclePeriod z / frobeniusScale := by
    filter_upwards [smallCircleDomain_open.mem_nhds (actualFrobenius_upper hs).2] with z hz
    exact (nativeSmallCirclePeriod_analytic z hz).differentiableAt.hasDerivAt.div_const
      frobeniusScale |>.deriv
  have hH := h2.congr_of_eventuallyEq he
  rw [hH.deriv]
  unfold actualFrobeniusF1 PainleveNativeElliptic.nativeRho
  field_simp
  ring

/-- The actual singular basis solves the original PF, obtained from its true unit Wronskian. -/
lemma actualFrobeniusF0_pf {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    deriv (deriv actualFrobeniusF0) s +
      (5 / (12 * s * (3 * s + 4))) * actualFrobeniusF0 s = 0 := by
  have h0 := actualFrobeniusF0_analytic s hs
  have h1 := actualFrobeniusF1_analytic s (actualFrobenius_upper hs).2
  have hh := (h0.differentiableAt.hasDerivAt.mul h1.deriv.differentiableAt.hasDerivAt).sub
    (h0.deriv.differentiableAt.hasDerivAt.mul h1.differentiableAt.hasDerivAt)
  have he : (fun z => actualFrobeniusF0 z * deriv actualFrobeniusF1 z -
      deriv actualFrobeniusF0 z * actualFrobeniusF1 z) =ᶠ[𝓝 s] fun _ => (1 : ℂ) := by
    filter_upwards [actualFrobeniusDomain_open.mem_nhds hs] with z hz
    exact actualFrobeniusWronskian_one hz
  have hzero := (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq he
  have hw := hh.unique hzero
  have hp := actualFrobeniusF1_pf hs
  have hc : (deriv (deriv actualFrobeniusF0) s +
      (5 / (12 * s * (3 * s + 4))) * actualFrobeniusF0 s) * actualFrobeniusF1 s = 0 := by
    linear_combination -hw + actualFrobeniusF0 s * hp
  exact (mul_eq_zero.mp hc).resolve_right (actualFrobeniusF1_ne_zero hs)

end WP.Analysis.PainleveActualFrobenius
