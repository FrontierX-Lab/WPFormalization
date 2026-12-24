import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingCost

/-! A lower bound for retaining a prescribed end subtree after
descending from any point of the designated interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

variable {x y : ℤ} {P : Forest → Prop} {W : ℤ → Forest → Prop} {b : ℝ}

theorem plain_floor (right : Bool) (hy : 1024 ≤ y)
    (hl : y ≤ x) (hr : x ≤ 3000001 * y) (hp : ∀ t, P t → hit y t) :
    crossing * amount P ≤ unmarked right y P x := by
  let f := unmarked right y P
  have he : amount P ≤ f y := amount_mono fun t h => Plain.leaf h
  have hs (z : ℤ) (hl : -(4000000 * y) < z) (hr : z < -y) :
      transfer y (fun t => f (-t)) z ≤ f (-z) := by
    rw [transfer_reverse]
    exact plain_step _ hy (by unfold strip; omega) hp
  have h := crossing_bound (x := -x) (l := -(4000000 * y)) (r := -y) hy (by omega)
    (fun t => f (-t)) (amount_nonneg _) (amount_nonneg P) (by simpa using he) hs
    (by omega) (by omega)
  rwa [neg_neg] at h

def reserveRate (W : ℤ → Forest → Prop) (y : ℤ) (b : ℝ) : Prop :=
  ∀ x, shelf y x → (∀ t, W x t → hit x t) ∧ b * rate y ≤ amount (W x)

theorem exposure (right : Bool) (hy : 1024 ≤ y) (hb : 0 ≤ b)
    (hw : reserveRate W y b) (hp : ∀ t, P t → hit y t)
    (ht : 3 * y < x) (ht' : x < 5 * y) :
    let z := x + 2999996 * y
    let f := reserved right y W P
    transfer y f z + b * (crossing * amount P) *
      (keep y * (∑ i, profile y (offspring x i)) * rate y / 12) ≤ f z := by
  intro z f
  have hx : shelf y z := by unfold shelf z; omega
  have h₀ := (keep_bounds hy).1
  have hk : 0 ≤ keep y := zero_le_one.trans h₀
  have h₁ := mul_nonneg crossing_pos.le (amount_nonneg P)
  have h₂ : 0 ≤ b * rate y := by unfold rate; positivity
  have he : (crossing * amount P) * ∑ i, profile y (offspring x i) ≤
      ∑ i, unmarked right y P (offspring z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hj : profile y (offspring x i) ≤ 1 :=
      profile_le hy (by unfold offspring; omega) (by unfold offspring; omega)
    exact (mul_le_of_le_one_right h₁ hj).trans (plain_floor _ hy
      (by unfold offspring z; omega) (by unfold offspring z; omega) hp)
  refine le_trans ?_ (plant_step right hy hx hp (hw _ hx).1 (hw _ hx).2 h₂)
  apply add_le_add_right
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hk) h₂) (by norm_num))
  exact le_of_eq (by ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
