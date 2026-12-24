import Mathlib

/-! A uniform circle integral bound for the genuine principal square root.
The proof uses the integrable angular majorant sqrt(pi)/sqrt(theta). -/
noncomputable section
namespace WP.Analysis
open MeasureTheory

def circleInverseSqrt (q θ : ℝ) : ℝ :=
  1/‖Complex.sqrt (1-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖

lemma complex_sqrt_norm_eq (z : ℂ) : ‖Complex.sqrt z‖=Real.sqrt ‖z‖ := by
  have he : (Complex.sqrt z)^2=z := by
    rw [Complex.sqrt,←Complex.cpow_mul_nat]
    norm_num
  have hn : ‖Complex.sqrt z‖^2=‖z‖ := by rw [←norm_pow,he]
  nlinarith [norm_nonneg (Complex.sqrt z),Real.sqrt_nonneg ‖z‖,
    Real.sq_sqrt (norm_nonneg z)]

lemma circle_gap_norm_sq (q θ : ℝ) :
    ‖(1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖^2=
      (1-q)^2+2*q*(1-Real.cos θ) := by
  have hr : ((1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)).re=1-q*Real.cos θ := by
    simp [Complex.exp_mul_I,Complex.mul_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  have hi : ((1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)).im= -q*Real.sin θ := by
    simp [Complex.exp_mul_I,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
  have ht := congrArg (fun x:ℝ => q^2*x) (Real.sin_sq_add_cos_sq θ)
  nlinarith

lemma circle_gap_norm_pos (q θ : ℝ) (hq : 0≤q) (hqlt : q<1) :
    0<‖(1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ := by
  have he := circle_gap_norm_sq q θ
  have hp : 0<(1-q)^2 := sq_pos_of_pos (by linarith)
  have hn : 0≤2*q*(1-Real.cos θ) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  nlinarith [norm_nonneg ((1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))]

lemma circleInverseSqrt_continuous (q : ℝ) (hq : 0≤q) (hqlt : q<1) :
    Continuous (circleInverseSqrt q) := by
  have hc : Continuous (fun θ:ℝ =>
      Real.sqrt ‖(1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖) := by fun_prop
  have hi := (continuous_const : Continuous (fun _:ℝ => (1:ℝ))).div hc (fun θ =>
    (Real.sqrt_pos.mpr (circle_gap_norm_pos q θ hq hqlt)).ne')
  change Continuous (fun θ:ℝ =>
    1/‖Complex.sqrt (1-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖)
  simp_rw [complex_sqrt_norm_eq]
  exact hi

lemma circle_gap_norm_angle_lower (q θ : ℝ) (hq : 1/2≤q)
    (hθ : 0≤θ) (hθpi : θ≤Real.pi) :
    θ/Real.pi≤‖(1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ := by
  have hc := Real.cos_le_one_sub_mul_cos_sq (x:=θ)
    (by rw [abs_of_nonneg hθ]; exact hθpi)
  have hcos : 2*(θ/Real.pi)^2≤1-Real.cos θ := by
    calc
      _ = 2/Real.pi^2*θ^2 := by field_simp
      _ ≤ _ := by linarith
  have hc0 := sub_nonneg.mpr (Real.cos_le_one θ)
  have hm : 1-Real.cos θ≤2*q*(1-Real.cos θ) := by nlinarith
  have he := circle_gap_norm_sq q θ
  have hquot : 0≤θ/Real.pi := div_nonneg hθ Real.pi_pos.le
  nlinarith [sq_nonneg (1-q),
    norm_nonneg ((1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))]

lemma circleInverseSqrt_pointwise_bound (q θ : ℝ) (hq : 1/2≤q)
    (hθ : 0<θ) (hθpi : θ≤Real.pi) :
    circleInverseSqrt q θ≤Real.sqrt Real.pi*θ^(-1/2:ℝ) := by
  have hlo := circle_gap_norm_angle_lower q θ hq hθ.le hθpi
  have hs := Real.sqrt_le_sqrt hlo
  have hp : 0<Real.sqrt (θ/Real.pi) := Real.sqrt_pos.mpr (div_pos hθ Real.pi_pos)
  have hpi : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [circleInverseSqrt,complex_sqrt_norm_eq]
  calc
    _ ≤ 1/Real.sqrt (θ/Real.pi) := one_div_le_one_div_of_le hp hs
    _ = Real.sqrt Real.pi*θ^(-1/2:ℝ) := by
      rw [Real.sqrt_div hθ.le,show (-1/2:ℝ)=-(1/2) by ring,
        Real.rpow_neg hθ.le,←Real.sqrt_eq_rpow]
      field_simp

lemma circleInverseSqrt_even (q θ : ℝ) : circleInverseSqrt q (-θ)=circleInverseSqrt q θ := by
  have h₁ := circle_gap_norm_sq q (-θ)
  have h₂ := circle_gap_norm_sq q θ
  rw [Real.cos_neg] at h₁
  have hn : ‖(1:ℂ)-(q:ℂ)*Complex.exp (((-θ:ℝ):ℂ)*Complex.I)‖=
      ‖(1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ := by
    nlinarith [norm_nonneg ((1:ℂ)-(q:ℂ)*Complex.exp (((-θ:ℝ):ℂ)*Complex.I)),
      norm_nonneg ((1:ℂ)-(q:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))]
  simp only [circleInverseSqrt,complex_sqrt_norm_eq,hn]

lemma circleInverseSqrt_positive_half_bound (q : ℝ) (hq : 1/2≤q) (hqlt : q<1) :
    (∫θ in (0:ℝ)..Real.pi, circleInverseSqrt q θ)≤2*Real.pi := by
  have hf : IntervalIntegrable (circleInverseSqrt q) volume 0 Real.pi :=
    (circleInverseSqrt_continuous q (by linarith) hqlt).intervalIntegrable 0 Real.pi
  have hg : IntervalIntegrable (fun θ:ℝ => Real.sqrt Real.pi*θ^(-1/2:ℝ)) volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -1/2)).const_mul _
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hf hg
    (fun θ hθ => circleInverseSqrt_pointwise_bound q θ hq hθ.1 hθ.2.le)
  apply hle.trans_eq
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -1/2))]
  norm_num only [show (-1/2:ℝ)+1=1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),sub_zero]
  rw [←Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem circleInverseSqrt_uniform_bound (q : ℝ) (hq : 1/2≤q) (hqlt : q<1) :
    IntervalIntegrable (circleInverseSqrt q) volume (-Real.pi) Real.pi ∧
      (∫θ in (-Real.pi)..Real.pi, circleInverseSqrt q θ)≤4*Real.pi := by
  have hc := circleInverseSqrt_continuous q (by linarith) hqlt
  refine ⟨hc.intervalIntegrable _ _,?_⟩
  have hneg : (∫θ in (-Real.pi)..0, circleInverseSqrt q θ)=
      ∫θ in (0:ℝ)..Real.pi, circleInverseSqrt q θ := by
    have he := intervalIntegral.integral_comp_neg (f:=circleInverseSqrt q) (a:=0) (b:=Real.pi)
    simpa only [neg_zero,circleInverseSqrt_even] using he.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-Real.pi) 0)
    (hc.intervalIntegrable 0 Real.pi),hneg]
  linarith [circleInverseSqrt_positive_half_bound q hq hqlt]

theorem inverse_sqrt_circle_integral_uniform :
    ∃ C : ℝ, 0<C ∧ ∀ρ r : ℝ, 0<ρ → ρ/2≤r → r<ρ →
      IntervalIntegrable (fun θ:ℝ =>
        1/‖Complex.sqrt (1-((r/ρ:ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖)
        volume (-Real.pi) Real.pi ∧
      (∫θ in (-Real.pi)..Real.pi,
        1/‖Complex.sqrt (1-((r/ρ:ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖)≤C := by
  refine ⟨4*Real.pi,by positivity,?_⟩
  intro ρ r hρ hr hlt
  have hq : (1/2:ℝ)≤r/ρ := (le_div_iff₀ hρ).mpr (by linarith)
  exact circleInverseSqrt_uniform_bound (r/ρ) hq ((div_lt_one hρ).mpr hlt)

end WP.Analysis
