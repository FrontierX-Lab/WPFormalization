import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingActive

/-! One-step recurrences for the two parts of the spine. On the
designated band the two contributions are disjoint. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def unmarked (right : Bool) (y : ℤ) (P : Forest → Prop) (x : ℤ) :=
  amount (Plain right y P x)

def reserved (right : Bool) (y : ℤ) (W : ℤ → Forest → Prop) (P : Forest → Prop) (x : ℤ) :=
  amount (Planted right y W P x)

variable {x y : ℤ} {P : Forest → Prop} {W : ℤ → Forest → Prop}
  {right : Bool} {u : ℝ}

theorem segment_cost (hy : 1024 ≤ y) (hx : strip y x)
    {C : ℤ → Forest → Prop} (hc : ∀ i t, C (offspring x i) t → hit (offspring x i) t)
    {R : Forest → Prop} (hu : u ≤ amount R) (hu' : 0 ≤ u) :
    keep y * (∑ i, amount (C (offspring x i))) * u / 12 ≤
      amount (batch right (clearBranch y x) R (fun i => C (offspring x i))) := by
  have ht := batch_lower right (clearBranch y x) R (fun i => C (offspring x i))
    (x := x) (fun _ h => h.1) hc
  refine le_trans ?_ ht
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hsum : 0 ≤ ∑ i, amount (C (offspring x i)) :=
    Finset.sum_nonneg fun _ _ => amount_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (clear_mass hy hx.1.le hx.2.le) hsum)
    hu hu' (mul_nonneg (amount_nonneg _) hsum)

theorem plain_step (right : Bool) (hy : 1024 ≤ y) (hx : strip y x)
    (hp : ∀ t, P t → hit y t) :
    transfer y (unmarked right y P) x ≤ unmarked right y P x := by
  refine (segment_cost (right := right) hy hx (C := Plain right y P)
    (fun _ _ h => h.hit hp) (clear_mass hy hx.1.le hx.2.le)
    (zero_le_one.trans (keep_bounds hy).1)).trans (amount_mono ?_)
  rintro _ ⟨l, i, t, r, hl, ht, hr, rfl⟩
  exact .node hx hl hr ht

theorem reserved_step (right : Bool) (W : ℤ → Forest → Prop)
    (hy : 1024 ≤ y) (hx : strip y x) (hp : ∀ t, P t → hit y t) :
    transfer y (reserved right y W P) x ≤ reserved right y W P x := by
  refine (segment_cost (right := right) hy hx (C := Planted right y W P)
    (fun _ _ h => h.hit hp) (clear_mass hy hx.1.le hx.2.le)
    (zero_le_one.trans (keep_bounds hy).1)).trans (amount_mono ?_)
  rintro _ ⟨l, i, t, r, hl, ht, hr, rfl⟩
  exact .plain hx hl hr ht

theorem plant_step (right : Bool) (hy : 1024 ≤ y) (hx : shelf y x)
    (hp : ∀ t, P t → hit y t) (hw : ∀ t, W x t → hit x t)
    (hu : u ≤ amount (W x)) (hu' : 0 ≤ u) :
    transfer y (reserved right y W P) x +
      keep y * (∑ i, unmarked right y P (offspring x i)) * u / 12 ≤ reserved right y W P x := by
  let L := clearBranch y x
  let C := fun i => Planted right y W P (offspring x i)
  let D := fun i => Plain right y P (offspring x i)
  have hd := batch_disjoint right L L (W x) C D (x := x)
    (fun _ h => h.1) (fun _ _ h => h.hit hp) (fun _ _ h => h.hit hp)
    (fun t ht ht' => ht.1.not_ge (hw _ ht'))
  refine (add_le_add (segment_cost (right := right) hy hx.strip (C := Planted right y W P)
    (fun _ _ h => h.hit hp) (clear_mass hy hx.strip.1.le hx.strip.2.le)
    (zero_le_one.trans (keep_bounds hy).1))
    (segment_cost (right := right) hy hx.strip (C := Plain right y P)
      (fun _ _ h => h.hit hp) hu hu')).trans ?_
  refine (amount_disjoint hd).trans_le (amount_mono ?_)
  rintro _ (⟨l, i, t, r, hl, ht, hr, rfl⟩ | ⟨l, i, t, r, hl, ht, hr, rfl⟩)
  · exact .plain hx.strip hl hr ht
  exact .wall hx hl hr ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
