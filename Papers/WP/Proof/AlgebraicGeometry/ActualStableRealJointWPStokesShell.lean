import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesAngular

/-! The logarithmic shell has a scale-independent signed radial integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile

theorem radial_change {a : ℝ} (ha : 0 < a) (P : ℝ → ℝ) :
    (∫ y in Ioo (0 : ℝ) 1, y * (2 / (a * y ^ 2) * P (2 * Real.log y / a))) =
      ∫ t in Iio 0, P t := by
  let u := fun x => 2 * Real.log x / a
  have hu : u '' Ioo (0 : ℝ) 1 = Iio 0 := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
        (Real.log_neg hx hx')) ha
    intro ht
    change t < 0 at ht
    exact ⟨Real.exp (t * a / 2), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht ha) (by norm_num))⟩, by
        unfold u
        rw [Real.log_exp]
        field_simp⟩
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt u (2 * x⁻¹ / a) (Ioo (0 : ℝ) 1) x :=
    (((Real.hasDerivAt_log hx.1.ne').const_mul 2).div_const a).hasDerivWithinAt
  have hm : InjOn u (Ioo (0 : ℝ) 1) := by
    intro x hx y hy he
    exact Real.log_injOn_pos hx.1 hy.1
      (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ((div_left_inj' ha.ne').mp he))
  rw [← hu, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hy' := hy.1
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 2 * y⁻¹ / a), smul_eq_mul]
  unfold u
  field_simp

theorem shell_integral {a : ℝ} (ha : 0 < a) (P : ℝ → ℝ) :
    (∫ z in ball (0 : ℂ) 1, shell a P z) = 2 * π * ∫ t in Iio 0, P t := by
  let f := (Iio (1 : ℝ)).indicator
    (fun y => 2 / (a * y ^ 2) * P (2 * Real.log y / a))
  have hf : (ball (0 : ℂ) 1).indicator (shell a P) = fun z => f ‖z‖ := by
    funext z
    simp [indicator, f, shell]
  have he : (∫ y in Ioi (0 : ℝ), y * f y) = ∫ t in Iio 0, P t := by
    have h : (fun y => y * f y) = (Iio (1 : ℝ)).indicator
        (fun y => y * (2 / (a * y ^ 2) * P (2 * Real.log y / a))) := by
      funext y
      simp only [f, indicator]
      split <;> simp
    rw [h, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
    exact radial_change ha P
  rw [← integral_indicator measurableSet_ball, hf, integral_fun_norm_addHaar]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, he]
  rw [Measure.real, Complex.volume_ball]
  norm_num
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
