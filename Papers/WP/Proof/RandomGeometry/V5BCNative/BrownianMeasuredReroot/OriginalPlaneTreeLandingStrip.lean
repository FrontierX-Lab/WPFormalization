import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingChoice

/-! Keep all unselected branches in a fixed strip. Their total
weight is sufficiently close to two for a diffusive crossing. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def clearBranch (y x : ℤ) (t : Forest) : Prop :=
  0 < floorLabel t x ∧ -(5000000 * y) < floorLabel (dual t) (-x)

theorem total_mass : amount (fun _ => True) = 2 := by
  exact HasSum.unique (marked_sum _) (treeWeight_sum.congr_fun fun t => by simp [markedMass])

theorem amount_compl (P : Forest → Prop) :
    amount P + amount (fun t => ¬P t) = 2 := by
  rw [amount_disjoint (fun _ h h' => h' h)]
  rw [← total_mass]
  exact congrArg amount (by ext; tauto)

private theorem tail_unit {x y : ℤ} (hy : 0 < y) (hx : y ≤ x) :
    hitMass x ≤ 4 / (y : ℝ) ^ 2 := by
  have hp := hy.trans_le hx
  have he : (y : ℝ) ≤ x := by exact_mod_cast hx
  rw [hit_formula hp.le]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

theorem clear_mass {x y : ℤ} (hy : 1024 ≤ y) (hx : y ≤ x) (hx' : x ≤ 4000000 * y) :
    keep y ≤ amount (clearBranch y x) := by
  have ht := amount_dual (fun t => floorLabel t (-x) ≤ -(5000000 * y))
  rw [amount_hit, sub_neg_eq_add] at ht
  have hu : amount (fun t => ¬clearBranch y x t) ≤
      amount (hit x) + amount (fun t => floorLabel (dual t) (-x) ≤ -(5000000 * y)) := by
    apply amount_union
    intro t h
    exact or_iff_not_imp_left.mpr fun h' => le_of_not_gt fun hh => h ⟨lt_of_not_ge h', hh⟩
  rw [amount_hit_zero, ht] at hu
  have he := hu.trans (add_le_add (tail_unit (by omega) hx)
    (tail_unit (by omega) (by omega : y ≤ -x + 5000000 * y)))
  have h₀ := amount_compl (clearBranch y x)
  unfold keep
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [h₀, he, inv_nonneg.mpr (sq_nonneg (y : ℝ))]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
