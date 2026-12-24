import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualExteriorRecessiveColumns
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleJumpIntegrable
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Integrability of the additive jumps on both actual unbounded exterior arms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open PainleveSpectralActual PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

/-- The literal coordinates of either physical affine exterior ray. -/
theorem actualExterior_displacement_coordinates (a t : ℝ) (upper : Bool) :
    (let z := if upper then kapaevPhysicalUpperRay a t else kapaevPhysicalLowerRay a t
     (z + 2 * (a : ℂ)).re = -t ∧
        (z + 2 * (a : ℂ)).im = (if upper then 1 else -1 : ℝ) * (Real.sqrt 3 * t)) := by
  cases upper <;> simp [kapaevPhysicalUpperRay,kapaevPhysicalLowerRay,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem actualExterior_phase_norm_le {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (upper : Bool) :
    let z := if upper then kapaevPhysicalUpperRay a t else kapaevPhysicalLowerRay a t
    ‖Complex.exp (-(kapaevG a z))‖ ≤ Real.exp (-4*a) * Real.exp (-(4/5:ℝ)*t) := by
  let r := 2*t/a
  have hr : 0 < r := by positivity
  have hAr : a*r = 2*t := by dsimp [r]; field_simp
  have hTail : 1 ≤ a*r := by rw [hAr]; linarith
  let ε : ℝ := if upper then 1 else -1
  have hε : ε^2 = 1 := by cases upper <;> norm_num [ε]
  have h := norm_kapaevExteriorHalfPhase_le ha hε hr.le hTail
  have hnorm : -(2/5 : ℝ)*(a*r) = -(4/5 : ℝ)*t := by rw [hAr]; ring
  rw [hnorm] at h
  have hAT : a*r/2 = t := by rw [hAr]; ring
  cases upper
  · have he := kapaev_lowerPhysicalRay_eq_scaled a r
    change kapaevPhysicalLowerRay a (a*r/2) = kapaevAiryScaledLeftRay a (-1) r at he
    rw [hAT] at he
    simpa [ε, kapaevExteriorHalfPhase, ← he] using h
  · have he := kapaev_upperPhysicalRay_eq_scaled a r
    change kapaevPhysicalUpperRay a (a*r/2) = kapaevAiryScaledLeftRay a 1 r at he
    rw [hAT] at he
    simpa [ε, kapaevExteriorHalfPhase, ← he] using h

private theorem eventually_sq_exp_small :
    ∀ᶠ t : ℝ in atTop, t^2 * Real.exp (-(2/5 : ℝ)*t) ≤ 1 := by
  let c : ℝ := 2/5
  have hc : 0 < c := by norm_num [c]
  have hT : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hT).const_mul (c⁻¹ ^ 2)
  rw [mul_zero] at h
  have hs : Tendsto (fun t : ℝ => t^2 * Real.exp (-c*t)) atTop (𝓝 0) := by
    refine h.congr fun t => ?_
    change c⁻¹ ^ 2 * ((c*t)^2 * Real.exp (-(c*t))) = t^2 * Real.exp (-c*t)
    field_simp
  exact (hs.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ ht => ht.le

set_option maxHeartbeats 1150000 in
-- Both physical rays share the same exact matrix estimate and compact input.
/-- The additive jump of the original divided frame on either physical
exterior ray is integrable on every tail starting at positive radius. -/
theorem actual_divided_exterior_jump_integrableOn {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (upper : Bool) (i j : Fin 2) :
    IntegrableOn (fun t : ℝ => (if upper then actualDividedUpperExteriorAdditiveJump a x t else
      actualDividedLowerExteriorAdditiveJump a x t) i j) (Ici r) := by
  let Z (t : ℝ) := if upper then kapaevPhysicalUpperRay a t else kapaevPhysicalLowerRay a t
  let F (t : ℝ) := actualCyclicUpperFrame (if upper then -1 else 2) x (Z t) * exteriorLowerEntry
  let G (t : ℝ) := if upper then actualDividedUpperExteriorAdditiveJump a x t else
    actualDividedLowerExteriorAdditiveJump a x t
  have hColumn : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ C * ‖Z t‖ := by
    cases upper
    · exact original_lower_exterior_recessive_column ha hx
    · exact original_upper_exterior_recessive_column ha hx
  obtain ⟨C,hC,hCol⟩ := hColumn
  have hSlit (t : ℝ) (ht : 0 < t) : Z t + 2*(a : ℂ) ∈ slitPlane := by
    right
    rw [(actualExterior_displacement_coordinates a t upper).2]
    have hs : 0 < Real.sqrt 3*t := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht
    cases upper <;> simp [hs.ne']
  have hZ : Continuous Z := by
    let ε : ℝ := if upper then 1 else -1
    have hRe (t : ℝ) : Z t = ((-2 * a - t : ℝ) : ℂ) +
        ((ε * (Real.sqrt 3 * t) : ℝ) : ℂ) * I := by
      cases upper <;> apply Complex.ext <;> simp [Z, ε, kapaevPhysicalLowerRay, kapaevPhysicalUpperRay,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    rw [funext hRe]
    fun_prop
  have hCont : ContinuousOn (fun t => G t i j) (Ici r) := by
    have hB (k : ℤ) : ContinuousOn (fun t => actualDividedSaddleBranch a x k (Z t) i j) (Ici r) := by
      intro t ht
      have h := (actualDividedSaddleBranch_analyticAt hx k (hSlit t (hr.trans_le ht))).continuousAt.comp hZ.continuousAt
      exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp h).continuousWithinAt
    cases upper
    · exact (hB 2).sub (hB 3)
    · exact (hB (-2)).sub (hB (-1))
  let b : ℝ := 2/5
  have hb : 0 < b := by norm_num [b]
  refine (hCont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop ?_
    (show IntegrableAtFilter (fun t : ℝ => Real.exp (-b*t)) atTop from
      ⟨Ioi r,Ioi_mem_atTop r,exp_neg_integrableOn_Ioi r hb⟩)
  let U := upperStokes (actualKapaevH 0 x - 4*(a : ℂ)^3)
  let A := C * (3+2*a)
  let B := 6*‖infinityUnit‖
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (-4*a)*(4*‖U‖*A*B),?_⟩
  filter_upwards [hCol,eventually_ge_atTop (1 : ℝ),eventually_sq_exp_small] with t hF ht hs
  let z := Z t
  let ξ := z + 2 * (a : ℂ)
  have hCoords : ξ.re = -t ∧ ξ.im = (if upper then 1 else -1 : ℝ)*(Real.sqrt 3*t) :=
    actualExterior_displacement_coordinates a t upper
  have hξ₁ : 1 ≤ ‖ξ‖ := by
    have h := Complex.re_le_norm (-ξ)
    rw [Complex.neg_re, norm_neg, hCoords.1, neg_neg] at h
    exact ht.trans h
  have hξ₂ : ‖ξ‖ ≤ 3*t := by
    have h := Complex.norm_le_abs_re_add_abs_im ξ
    rw [hCoords.1,hCoords.2,abs_mul,abs_neg,abs_of_nonneg (zero_le_one.trans ht),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans ht))] at h
    have hS : |(if upper then 1 else -1 : ℝ)| = 1 := by cases upper <;> norm_num
    rw [hS,one_mul] at h
    have hS₂ : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hS₂ (zero_le_one.trans ht)])
  have hzB : ‖z‖ ≤ (3+2*a)*t := by
    have h := norm_sub_le ξ (2*(a : ℂ))
    rw [show ξ - 2*(a : ℂ) = z by dsimp [ξ]; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    exact h.trans (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht)])
  have hG : G t = (I * Complex.exp (-(kapaevG a z))) • (U * F t * branchGaugeInv ξ) := by
    cases upper
    · exact actual_divided_lower_exterior_jump_second_column (zero_lt_one.trans_le ht) hx hZero
    · exact actual_divided_upper_exterior_jump_second_column (zero_lt_one.trans_le ht) hx hZero
  have hF' : ‖F t‖ ≤ A*t := by
    exact hF.trans ((mul_le_mul_of_nonneg_left hzB hC).trans_eq (by dsimp [A]; ring))
  have hInv : ‖branchGaugeInv ξ‖ ≤ B*t := by
    have hB₀ : 0 ≤ 2 * ‖infinityUnit‖ := by positivity
    calc
      _ ≤ 2 * ‖infinityUnit‖ * ‖ξ‖ := norm_branchGaugeInv_le_linear_radius hξ₁
      _ ≤ 2 * ‖infinityUnit‖ * (3 * t) := mul_le_mul_of_nonneg_left hξ₂ hB₀
      _ = _ := by dsimp [B]; ring
  have hExp := actualExterior_phase_norm_le ha ht upper
  have hM : ‖U*F t*branchGaugeInv ξ‖ ≤ 4*‖U‖*(A*t)*(B*t) := by
    calc
      _ ≤ 2*‖U*F t‖*‖branchGaugeInv ξ‖ := mat2_norm_mul_le _ _
      _ ≤ 2*(2*‖U‖*(A*t))*(B*t) := by
        have hUF : ‖U*F t‖ ≤ 2*‖U‖*(A*t) :=
          (mat2_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hF' (by positivity))
        gcongr
      _ = _ := by ring
  change ‖G t i j‖ ≤ _
  have hExponent : Real.exp (-(4/5:ℝ)*t) = Real.exp (-b*t)*Real.exp (-b*t) := by
    rw [←Real.exp_add]
    congr 1
    norm_num [b]
    ring
  calc
    _ ≤ ‖G t‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    _ = ‖Complex.exp (-(kapaevG a z))‖ * ‖U*F t*branchGaugeInv ξ‖ := by
      rw [hG,norm_smul,norm_mul,Complex.norm_I,one_mul]
    _ ≤ (Real.exp (-4*a)*Real.exp (-(4/5:ℝ)*t))*(4*‖U‖*(A*t)*(B*t)) :=
      mul_le_mul hExp hM (norm_nonneg _) (by positivity)
    _ = (Real.exp (-4*a)*(4*‖U‖*A*B))*Real.exp (-b*t)*(t^2*Real.exp (-b*t)) := by
      rw [hExponent]
      ring
    _ ≤ _ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (by positivity) hs


end WP.Analysis.PainleveKapaevSaddleActual
