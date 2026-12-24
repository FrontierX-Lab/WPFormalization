import Papers.WP.Proof.Analysis.Painleve.Borel.ActualSlitConjugation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedFamilyLeading
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedSaddleLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedDerivatives

/-! The two original scalar branches are conjugate on the literal physical deformation ray. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveKapaevActual PainleveGIKMActual
open PainleveBorel PainleveCCHActual PainleveAdjacentActual PainleveOrderedJumpActual
open PainleveCommonRealization
open PainleveNativeActual WP.External.PainleveAnalytic
open scoped Topology ComplexConjugate

private theorem conjugate_ray (φ t : ℝ) : conj (ray φ t) = ray (-φ) t := by
  unfold ray
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

private theorem slitLaplace_conj {φ : ℝ} (hφ : 0 < φ) (hφπ : φ < Real.pi) (ξ : ℝ) :
    laplaceAlong slitBorelH (-φ) ξ = conj (laplaceAlong slitBorelH φ ξ) := by
  unfold laplaceAlong
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hIm : (ray φ t).im = t * Real.sin φ := by
    simp [ray, Complex.mul_im, Complex.exp_im, Complex.mul_re]
  have hS : ray φ t ∈ borelSlit := by
    left
    rw [hIm]
    exact (mul_pos (show 0 < t from ht) (Real.sin_pos_of_pos_of_lt_pi hφ hφπ)).ne'
  have hExp : conj (exp (I * (φ : ℂ))) = exp (I * ((-φ : ℝ) : ℂ)) := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]
  rw [map_mul, map_mul, hExp, ← slitBorelH_conj hS, conjugate_ray, ← exp_conj,
    map_mul, map_neg, conj_ofReal, conjugate_ray]

private theorem eventually_ordered_family_conj : ∀ᶠ Z : ℝ in atTop,
    family 1 (Z : ℂ) = conj (family 0 (Z : ℂ)) := by
  let φ := Real.pi / 4
  have hφ : 0 < φ := by unfold φ; positivity [Real.pi_pos]
  have hφπ : φ < Real.pi / 2 := by unfold φ; linarith only [Real.pi_pos]
  obtain ⟨R, _, hU⟩ := actualNativeSolution_original_ray .upper φ hφ hφπ
  obtain ⟨T, _, hL⟩ := actualNativeSolution_original_ray .lower φ hφ hφπ
  let ξ (Z : ℝ) := PainleveNativeActual.action * Real.rpow Z (5 / 4)
  have hξ : Tendsto ξ atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul_atTop
    PainleveNativeActual.action_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), hξ.eventually_ge_atTop R, hξ.eventually_ge_atTop T]
    with Z hZ hR hT
  obtain ⟨hCoord, hRoot⟩ := original_action_coordinate Z hZ
  have hU' : nativeTransform (family 1) (ξ Z : ℂ) = laplaceAlong slitBorelH (-φ) (ξ Z) := by
    rw [native_family_sides.1]
    simpa only [sideSign, one_mul, neg_one_mul] using hU (ξ Z) hR
  have hL' : nativeTransform (family 0) (ξ Z : ℂ) = laplaceAlong slitBorelH φ (ξ Z) := by
    rw [native_family_sides.2]
    simpa only [sideSign, neg_one_mul, neg_neg, one_mul] using hL (ξ Z) hT
  change coordinate (ξ Z : ℂ) = (Z : ℂ) at hCoord
  change fifthRoot (ξ Z : ℂ) ^ 2 = (Real.sqrt Z : ℂ) at hRoot
  rw [← hCoord, ← nativeTransform_reconstruct (family 1) (ξ Z : ℂ),
    ← nativeTransform_reconstruct (family 0) (ξ Z : ℂ), hU', hL', hRoot,
    slitLaplace_conj hφ (by linarith only [hφπ, Real.pi_pos]), map_mul, map_sub, map_add,
    map_div₀, map_mul, map_pow, map_ofNat, map_ofNat, map_one, conj_ofReal, conj_ofReal]

/-- The selected actual physical scalar branches reflect into one another along the same real ray. -/
theorem eventually_actualKapaevOrderedY_conj : ∀ᶠ a : ℝ in atTop,
    actualKapaevY 0 (kapaevOrderedDeformation a) = conj (actualKapaevY (-1) (kapaevOrderedDeformation a)) := by
  filter_upwards [kapaevOrderedSaddleCoordinate_tendsto.eventually eventually_ordered_family_conj]
    with a ha
  obtain ⟨hL, hR⟩ := actualKapaevOrderedSaddlePair a
  let R₂ : ℂ := ((Real.rpow 6 (-1 / 5 : ℝ) : ℝ) : ℂ) ^ 2
  change actualKapaevY 0 (kapaevOrderedDeformation a) =
    R₂ * family 1 (kapaevOrderedSaddleCoordinate a : ℂ) at hL
  change actualKapaevY (-1) (kapaevOrderedDeformation a) =
    R₂ * family 0 (kapaevOrderedSaddleCoordinate a : ℂ) at hR
  rw [hL, hR, ha, map_mul, show conj R₂ = R₂ by simp [R₂]]

end WP.Analysis.PainleveKapaevSaddleActual
