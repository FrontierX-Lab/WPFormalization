import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeStein

/-! The exact coefficients of physical-time evaluation, and their limiting
covariance. The only mesh error is one partially traversed interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open Filter WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring
open scoped Topology unitInterval

variable {m : ℕ}


def ratio (m : ℕ) : ℝ := (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹

theorem ratio_pos (m : ℕ) : 0 < ratio m := by unfold ratio; positivity

theorem ratio_sq (m : ℕ) : (ratio m) ^ 2 = ((2 * m + 1 : ℕ) : ℝ)⁻¹ := by
  rw [ratio, inv_pow, Real.sq_sqrt (by positivity)]

theorem tendsto_slots : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)

theorem tendsto_ratio : Tendsto ratio atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_slots).inv_tendsto_atTop

private def ramp (m : ℕ) (t : I) (i : ℕ) : ℝ :=
  actualMarkedArityRamp (((2 * m + 1 : ℕ) : ℝ) * t.val - i)

private theorem ramp_bounds (m : ℕ) (t : I) (i : ℕ) :
    0 ≤ ramp m t i ∧ ramp m t i ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_sum (m : ℕ) (t : I) :
    ∑ i : Fin (2 * m + 1), ramp m t i.val = ((2 * m + 1 : ℕ) : ℝ) * t.val :=
  actualMarkedArityRamp_sum_time _ _

private theorem ramp_step (m : ℕ) (s t : I) (hst : s ≤ t) (i : ℕ) :
    0 ≤ ramp m s i - ramp m s i * ramp m t i ∧
    ramp m s i - ramp m s i * ramp m t i ≤ ramp m s i - ramp m s (i + 1) := by
  have hs := ramp_bounds m s i
  have ht := ramp_bounds m t i
  refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right hs.1 ht.2), sub_le_sub_left ?_ _⟩
  by_cases h : ((2 * m + 1 : ℕ) : ℝ) * s.val - i ≤ 1
  · have he : ramp m s (i + 1) = 0 := by
      unfold ramp actualMarkedArityRamp
      rw [max_eq_left (by push_cast at h ⊢; linarith), min_eq_right zero_le_one]
    rw [he]
    exact mul_nonneg hs.1 ht.1
  · have h₁ : 1 ≤ ((2 * m + 1 : ℕ) : ℝ) * s.val - i := le_of_not_ge h
    have h₂' : 1 ≤ ((2 * m + 1 : ℕ) : ℝ) * t.val - i :=
      h₁.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (show s.val ≤ t.val from hst) (Nat.cast_nonneg _)) _)
    have he (u : I) (hu : 1 ≤ ((2 * m + 1 : ℕ) : ℝ) * u.val - i) : ramp m u i = 1 :=
      min_eq_left (hu.trans (le_max_right _ _))
    rw [he _ h₁, he _ h₂', mul_one]
    exact (ramp_bounds _ _ _).2

private theorem ramp_pair_aux (m : ℕ) (s t : I) (hst : s ≤ t) :
    |((2 * m + 1 : ℕ) : ℝ) * s.val -
      ∑ i : Fin (2 * m + 1), ramp m s i.val * ramp m t i.val| ≤ 1 := by
  rw [← ramp_sum, ← Finset.sum_sub_distrib, abs_of_nonneg (Finset.sum_nonneg
    (fun i _ => (ramp_step m s t hst i.val).1))]
  apply (Finset.sum_le_sum fun i _ => (ramp_step m s t hst i.val).2).trans
  rw [Fin.sum_univ_eq_sum_range (fun i => ramp m s i - ramp m s (i + 1)),
    Finset.sum_range_sub']
  exact (sub_le_self _ (ramp_bounds _ _ _).1).trans (ramp_bounds _ _ _).2

private theorem ramp_pair (m : ℕ) (s t : I) :
    |(∑ i : Fin (2 * m + 1), ramp m s i.val * ramp m t i.val) -
      ((2 * m + 1 : ℕ) : ℝ) * min s.val t.val| ≤ 1 := by
  rw [abs_sub_comm]
  rcases le_total s t with h | h
  · rw [min_eq_left (show s.val ≤ t.val from h)]
    exact ramp_pair_aux m s t h
  · rw [min_eq_right (show t.val ≤ s.val from h)]
    simp_rw [mul_comm (ramp m s _)]
    exact ramp_pair_aux m t s h

/-- Evaluation after removing the one-step endpoint drift. -/
def weightAt (t : I) (i : Fin (2 * m + 1)) : ℝ := ratio m * (ramp m t i.val - t.val)

theorem weightAt_zero (t : I) (m : ℕ) : ∑ i : Fin (2 * m + 1), weightAt t i = 0 := by
  simp only [weightAt, ← Finset.mul_sum, Finset.sum_sub_distrib, ramp_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, mul_zero]

theorem weightAt_bound (t : I) (i : Fin (2 * m + 1)) : |weightAt t i| ≤ ratio m := by
  rw [weightAt, abs_mul, abs_of_pos (ratio_pos _)]
  exact mul_le_of_le_one_right (ratio_pos _).le (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ t.property.1).trans (ramp_bounds _ _ _).2,
      (sub_le_self _ (ramp_bounds _ _ _).1).trans t.property.2⟩)

theorem weightAt_projection (t : I) (w : OddBridge m) :
    projection (weightAt t) w = w.rootedPath.1 t + ratio m * t.val := by
  have hs (i : Fin (2 * m + 1)) : w.step i = ((w.arityWord i).1 : ℝ) - 1 := by
    simp [step, sign, actualBCMarkedOffspringStep]
  simp only [projection, weightAt, mul_assoc, sub_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, step_sum, mul_neg, mul_one, sub_neg_eq_add, mul_add]
  congr 1
  simp_rw [hs]
  rfl

private theorem weightAt_pair (m : ℕ) (s t : I) :
    ∑ i : Fin (2 * m + 1), weightAt s i * weightAt t i =
      ((2 * m + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 * m + 1), ramp m s i.val * ramp m t i.val) -
        s.val * t.val := by
  have h (i : Fin (2 * m + 1)) :
      weightAt s i * weightAt t i =
        (ratio m) ^ 2 * (ramp m s i.val * ramp m t i.val -
          t.val * ramp m s i.val - s.val * ramp m t i.val + s.val * t.val) := by
    unfold weightAt
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, ratio_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ramp_sum, ramp_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem weightAt_limit (s t : I) :
    Tendsto (fun m : ℕ => ∑ i : Fin (2 * m + 1), weightAt s i * weightAt t i) atTop
      (𝓝 (min s.val t.val - s.val * t.val)) := by
  simp_rw [weightAt_pair]
  apply Filter.Tendsto.sub_const
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_slots.inv_tendsto_atTop
  intro m
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Real.norm_eq_abs, ← inv_mul_cancel_left₀ hn (min s.val t.val), ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 * m + 1 : ℕ) : ℝ)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (ramp_pair m s t)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
