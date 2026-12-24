import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNegativeParameter
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicSpectralFrames

/-! The actual ordered jump on the original negative deformation ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter PainleveKapaevActual PainleveGIKMActual PainleveOrderedJumpActual
open scoped Topology

private def nativeRadius : ℝ := Real.rpow 6 (-1 / 5 : ℝ)

private lemma nativeRadius_pos : 0 < nativeRadius := Real.rpow_pos_of_pos (by norm_num) _

/-- The positive native coordinate of the original physical deformation. -/
def kapaevOrderedSaddleCoordinate (a : ℝ) : ℝ := 6 * nativeRadius * a ^ 2

private lemma negative_parameter_eq (a : ℝ) :
    kapaevScale * (-6 * (a : ℂ) ^ 2) = kapaevRotation 1 * (kapaevOrderedSaddleCoordinate a : ℂ) := by
  rw [negativeKapaev_scaled_parameter]
  change WP.External.PainleveAnalytic.ray (-4 * Real.pi / 5) (kapaevOrderedSaddleCoordinate a) = _
  unfold WP.External.PainleveAnalytic.ray kapaevRotation
  norm_num only [Int.cast_one, mul_one]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma kapaevScale_sq_eq_radius_rotation :
    kapaevScale ^ 2 = (nativeRadius : ℂ) ^ 2 * kapaevRotation 1 ^ 2 := by
  have h := negative_parameter_eq 1
  norm_num [kapaevOrderedSaddleCoordinate, Complex.ofReal_mul] at h
  have hScale : kapaevScale = -(nativeRadius : ℂ) * kapaevRotation 1 := by linear_combination -h / 6
  rw [hScale, mul_pow, neg_sq]

/-- The pair of original scalar functions at the physical saddle is the ordered native pair. -/
theorem actualKapaevOrderedSaddlePair (a : ℝ) :
    actualKapaevY 0 (-6 * (a : ℂ) ^ 2) =
      (nativeRadius : ℂ) ^ 2 * family 1 (kapaevOrderedSaddleCoordinate a : ℂ) ∧
    actualKapaevY (-1) (-6 * (a : ℂ) ^ 2) =
      (nativeRadius : ℂ) ^ 2 * family 0 (kapaevOrderedSaddleCoordinate a : ℂ) := by
  let z := (kapaevOrderedSaddleCoordinate a : ℂ)
  have hRot : kapaevRotation 1 * kapaevRotation (-1) = 1 := kapaevRotation_mul_neg 1
  have hRot' : kapaevRotation (-1) * kapaevRotation 1 = 1 := by rw [mul_comm, hRot]
  constructor
  · rw [actualKapaevY, negative_parameter_eq, kapaevScale_sq_eq_radius_rotation, family_zero]
    change ((nativeRadius : ℂ) ^ 2 * kapaevRotation 1 ^ 2) * baseSolution (kapaevRotation 1 * z) =
      (nativeRadius : ℂ) ^ 2 * (kapaevRotation 1 ^ 2 * baseSolution (kapaevRotation 1 * z))
    exact mul_assoc _ _ _
  · rw [actualKapaevY, negative_parameter_eq, kapaevScale_sq_eq_radius_rotation]
    change ((nativeRadius : ℂ) ^ 2 * kapaevRotation 1 ^ 2) *
        (kapaevRotation (-1) ^ 2 * baseSolution (kapaevRotation (-1) * (kapaevRotation 1 * z))) =
      (nativeRadius : ℂ) ^ 2 * family 0 z
    rw [family_zero, ← mul_assoc (kapaevRotation (-1)), hRot', one_mul, ← mul_assoc,
      mul_assoc ((nativeRadius : ℂ) ^ 2), ← mul_pow, hRot, one_pow, mul_one]

private lemma ordered_coordinate_eq (a : ℝ) :
    kapaevOrderedSaddleCoordinate a = Real.rpow 6 (4 / 5 : ℝ) * a ^ 2 := by
  unfold kapaevOrderedSaddleCoordinate nativeRadius
  have hC : (6 : ℝ) * Real.rpow 6 (-1 / 5 : ℝ) = Real.rpow 6 (4 / 5 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    nth_rewrite 1 [← Real.rpow_one (6 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
    norm_num
  rw [hC]

theorem kapaevOrderedSaddleCoordinate_tendsto : Tendsto kapaevOrderedSaddleCoordinate atTop atTop :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop
    (mul_pos (by norm_num) nativeRadius_pos)

private lemma kapaevOrderedSaddle_action {a : ℝ} (ha : 0 < a) :
    PainleveNativeActual.action * Real.rpow (kapaevOrderedSaddleCoordinate a) (5 / 4 : ℝ) =
      (48 / 5 : ℝ) * saddleScale a := by
  have hC : Real.rpow (kapaevOrderedSaddleCoordinate a) (5 / 4 : ℝ) =
      6 * Real.rpow a (5 / 2 : ℝ) := by
    simp only [ordered_coordinate_eq, Real.rpow_eq_pow]
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le]
    norm_num
  rw [PainleveNativeActual.action, hC, saddleScale, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_eq_rpow a, ← Real.rpow_natCast a 2]
  have hScale : a ^ (2 : ℝ) * (Real.sqrt 3 * a ^ (1 / 2 : ℝ)) =
      Real.sqrt 3 * a ^ (5 / 2 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add ha]
    norm_num
  norm_num only [Nat.cast_ofNat, Real.rpow_eq_pow]
  rw [hScale]
  ring

private lemma kapaevOrderedSaddle_algebraicScale {a : ℝ} (ha : 0 < a) :
    Real.rpow a (1 / 4 : ℝ) * nativeRadius ^ 2 *
      Real.rpow (kapaevOrderedSaddleCoordinate a) (-1 / 8 : ℝ) = (Real.sqrt 6)⁻¹ := by
  have hC : Real.rpow (kapaevOrderedSaddleCoordinate a) (-1 / 8 : ℝ) =
      Real.rpow 6 (-1 / 10 : ℝ) * Real.rpow a (-1 / 4 : ℝ) := by
    simp only [ordered_coordinate_eq, Real.rpow_eq_pow]
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le]
    norm_num
  simp only [hC, nativeRadius, Real.rpow_eq_pow]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ = (Real.rpow a (1 / 4 : ℝ) * Real.rpow a (-1 / 4 : ℝ)) *
        (Real.rpow 6 ((-1 / 5 : ℝ) * 2) * Real.rpow 6 (-1 / 10 : ℝ)) := by
      simp only [Real.rpow_eq_pow]
      ring
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add ha, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num

/-- The scaled original scalar difference carries the exact symbolic multiplier on the saddle. -/
theorem actualKapaevOrderedSaddle_tendsto :
    Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a) *
      (actualKapaevY 0 (-6 * (a : ℂ) ^ 2) - actualKapaevY (-1) (-6 * (a : ℂ) ^ 2)))
      atTop (𝓝 ((Real.sqrt 6 : ℂ)⁻¹ * piStokesMultiplier)) := by
  apply ((actualOrderedPhi_tendsto.comp kapaevOrderedSaddleCoordinate_tendsto).const_mul
    ((Real.sqrt 6 : ℂ)⁻¹)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  let z := kapaevOrderedSaddleCoordinate a
  have hz : 0 < z := by dsimp only [z, kapaevOrderedSaddleCoordinate]; positivity [nativeRadius_pos]
  have hE : -2 * kapaevG a a = ((PainleveNativeActual.action * Real.rpow z (5 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [kapaevG_saddle ha, kapaevOrderedSaddle_action ha]
    push_cast
    ring
  have hP := actualKapaevOrderedSaddlePair a
  have hK : (Real.rpow a (1 / 4 : ℝ) : ℂ) * (nativeRadius : ℂ) ^ 2 *
      (Real.rpow z (-1 / 8 : ℝ) : ℂ) = (Real.sqrt 6 : ℂ)⁻¹ := by
    exact_mod_cast kapaevOrderedSaddle_algebraicScale ha
  change (Real.sqrt 6 : ℂ)⁻¹ * actualOrderedPhi z = _
  rw [hP.1, hP.2, hE, ← mul_sub, ← hK]
  unfold actualOrderedPhi
  rw [exp_neg]
  field_simp [Complex.exp_ne_zero, Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz _).ne']
  rfl

end WP.Analysis.PainleveKapaevSaddleActual
