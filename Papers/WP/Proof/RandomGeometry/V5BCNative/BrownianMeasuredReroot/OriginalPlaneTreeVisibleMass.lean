import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleExpected
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

/-! A critical tree has many low visible vertices with mass comparable to H⁻².
Subtract the small-count contribution using the exact first-hit law and
bound the large-count contribution by the second moment. -/

noncomputable section
set_option autoImplicit false
open Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

def level (R x : ℤ) := (R : ℝ) ^ 2 * ((x : ℝ) - R) ^ 2 / 16

def rich (H R x : ℤ) (t : Forest) := level R x < (visible H R t x : ℝ)

theorem positive_hits (H R x : ℤ) (t : Forest) (ht : 0 < visible H R t x) :
    floorLabel t (x - R) ≤ 0 := by
  rw [sub_eq_add_neg, floor_shift]
  suffices floorLabel t x ≤ R by omega
  induction t generalizing x with
  | nil =>
    rw [visible] at ht
    rw [floorLabel]
    split at ht <;> omega
  | node i l r hl hr =>
    rw [visible] at ht
    rw [floorLabel]
    split at ht
    · by_cases h : 0 < visible H R l (offspring x i)
      · exact (min_le_left _ _).trans (hl _ h)
      · exact (min_le_right _ _).trans (hr _ (by omega))
    · omega

theorem level_hit {R x : ℤ} (hx : R < x) :
    level R x * hitMass (x - R) ≤ (R : ℝ) ^ 2 / 4 := by
  rw [level, hit_formula (by omega)]
  push_cast
  have h : (0 : ℝ) < x - R := sub_pos.mpr (by exact_mod_cast hx)
  have hh : ((x : ℝ) - R) ^ 2 / ((x - R + 1) * (x - R + 2)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  have hv := mul_le_mul_of_nonneg_left hh (sq_nonneg (R : ℝ))
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem upper_le {R H x : ℤ} (hr : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ H) :
    upper H R x ≤ 100 * (R : ℝ) ^ 4 * (H : ℝ) ^ 2 := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hr' : (0 : ℝ) < R := by linarith
  have hX : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hh : (x : ℝ) ≤ H := by exact_mod_cast hx'
  have hc : cap R ≤ 6 * (R : ℝ) ^ 2 := by unfold cap; nlinarith
  have hc' : 0 ≤ cap R := by unfold cap; positivity
  have hs : spread R ≤ 100 * (R : ℝ) ^ 4 := by
    unfold spread
    linarith [pow_le_pow_left₀ hc' hc 2, one_le_pow₀ hR (n := 4)]
  rw [upper, mul_assoc]
  exact mul_le_mul hs (by nlinarith)
    (mul_nonneg hX (sub_nonneg.mpr hh)) (by positivity)

private theorem visible_one (H R x : ℤ) (t : Forest) {c : ℝ} (hc : 0 < c) :
    treeWeight t * (visible H R t x : ℝ) ≤
      level R x * (if floorLabel t (x - R) ≤ 0 then treeWeight t else 0) +
      treeWeight t * (visible H R t x : ℝ) ^ 2 / c +
      c / 4 * markedMass (rich H R x) t := by
  have hw := treeWeight_pos t
  have hl : 0 ≤ level R x := by unfold level; positivity
  have ha : 0 ≤ level R x * (if floorLabel t (x - R) ≤ 0 then treeWeight t else 0) := by
    split <;> positivity
  by_cases h : rich H R x t
  · rw [markedMass, ite_eq_left h]
    have hs := mul_nonneg hw.le (sq_nonneg (2 * (visible H R t x : ℝ) - c))
    have he : treeWeight t * (visible H R t x : ℝ) ≤
        treeWeight t * (visible H R t x : ℝ) ^ 2 / c + c / 4 * treeWeight t := by
      field_simp
      nlinarith only [hs, sq_nonneg (2 * (visible H R t x : ℝ) - c)]
    linarith only [he, ha]
  · rw [markedMass, ite_eq_right h, mul_zero, add_zero]
    by_cases ht : 0 < visible H R t x
    · rw [ite_eq_left (positive_hits H R x t ht)]
      exact le_add_of_le_of_nonneg
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_of_not_gt h) hw.le)
        (by positivity)
    · rw [Nat.eq_zero_of_not_pos ht, Nat.cast_zero]
      simpa using ha

theorem rich_mass {H R x : ℤ} (hr : 0 < R) (hx : R < x) (hh : 2 * x ≤ H) :
    ∃ n : ℕ, 1 / (400 * (H : ℝ) ^ 2) ≤ restrictedTotal (rich H R x) n := by
  have hR : R < H := by omega
  have hx₀ : 0 ≤ x := by omega
  have hx₁ : x ≤ H := by omega
  have hr' : (0 : ℝ) < R := by exact_mod_cast hr
  have hh' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hu := first_limit hr hR hx₀ hx₁
  rw [mean_exact hr hR hx₀ hx₁] at hu
  have hl : 3 * (R : ℝ) ^ 2 / 4 < green H R x :=
    lt_of_lt_of_le (by nlinarith) (green_large hr hx hh)
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds hl)).exists
  change 3 * (R : ℝ) ^ 2 / 4 < firstAt H R n x at hn
  let c := 400 * (R : ℝ) ^ 2 * (H : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hs := Finset.sum_le_sum (s := trees n) fun t _ => visible_one H R x t hc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hs
  change firstAt H R n x ≤
    level R x * (∑ t ∈ trees n, if floorLabel t (x - R) ≤ 0 then treeWeight t else 0) +
    secondAt H R n x / c + c / 4 * restrictedTotal (rich H R x) n at hs
  have ha : level R x * (∑ t ∈ trees n,
      if floorLabel t (x - R) ≤ 0 then treeWeight t else 0) ≤ (R : ℝ) ^ 2 / 4 := by
    refine le_trans (b := level R x * hitMass (x - R)) ?_ (level_hit hx)
    refine mul_le_mul_of_nonneg_left ?_ (by unfold level; positivity)
    rw [← (hit_mass (x - R)).tsum_eq]
    exact (hit_mass (x - R)).summable.sum_le_tsum _ fun t _ =>
      by split <;> first | exact (treeWeight_pos t).le | exact le_rfl
  have hb : secondAt H R n x / c ≤ (R : ℝ) ^ 2 / 4 := by
    rw [div_le_iff₀ hc]
    refine (moments_le hr hR n hx₀ hx₁).2.trans ((upper_le hr hx₀ hx₁).trans ?_)
    exact le_of_eq (by unfold c; ring)
  have hd : (R : ℝ) ^ 2 / 4 ≤ c / 4 * restrictedTotal (rich H R x) n :=
    by linarith only [ha, hb, hs, hn]
  refine ⟨n, ?_⟩
  refine le_of_mul_le_mul_left ?_ (show 0 < c / 4 by positivity)
  refine le_trans ?_ hd
  exact le_of_eq (by unfold c; field_simp)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
