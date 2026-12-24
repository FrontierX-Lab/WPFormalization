import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellRatio

/-! The displacement of the terminal subtree and that of the upper
frames are controlled separately. A prescribed rare terminal event
therefore retains a relative tail estimate after extension. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def extension (right : Bool) (y x : ℤ) (P : Forest → Prop) :=
  joined (valid right y x) P

def outside (P : Forest → Prop) (x H : ℤ) (t : Forest) : Prop :=
  P t ∧ ¬within x H t

def inside (P : Forest → Prop) (x H : ℤ) (t : Forest) : Prop :=
  P t ∧ within x H t

variable {x y H : ℤ} {right : Bool} {P Q : Forest → Prop} {a : ℝ}

theorem split_mass (P : Forest → Prop) (y H : ℤ) :
    amount (inside P y H) + amount (outside P y H) = amount P := by
  rw [amount_disjoint (fun _ h h' => h'.2 h.2)]
  exact congrArg amount (by ext; unfold inside outside; tauto)

theorem extension_hit (hp : ∀ t, P t → hit y t) {t : Forest} (h : extension right y x P t) :
    hit x t := by
  obtain ⟨p, u, hc, hu, rfl⟩ := h
  exact hc.hit (hp _ hu)

theorem extension_mass (right : Bool) (x : ℤ) (hp : ∀ t, P t → hit y t) :
    amount (extension right y x P) = mass (valid right y x) * amount P :=
  joined_product (fun _ h => h) hp

theorem lift_bound (right : Bool) (hy : 0 ≤ y) (hx : y ≤ x)
    (hp : ∀ t, P t → hit y t) (ha : amount P ≤ a * hitMass y) :
    amount (extension right y x P) ≤ a * hitMass x := by
  rw [extension_mass right x hp, ← valid_mass right hy hx, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left ha (mass_nonneg _)

theorem tail_bound (right : Bool) (hy : 0 < y) (hx : 2 * y ≤ x) (hH : 2 * x ≤ H)
    (hp : ∀ t, P t → hit y t) (ha : amount P ≤ a * hitMass y) (ha' : 0 ≤ a)
    (he : amount (outside P y H) ≤ a * charge y H * hitMass y) :
    amount (outside (extension right y x P) x H) ≤ a * (charge x H / 2) * hitMass x := by
  let C := fun p => valid right y x p ∧ ¬within x H (plug p .nil)
  have hu : amount (outside (extension right y x P) x H) ≤
      amount (extension right y x (outside P y H)) + amount (joined C P) := by
    apply amount_union
    rintro _ ⟨⟨p, t, hp', ht, rfl⟩, hh⟩
    by_cases hi : within y H t
    · have ho : ¬within x H (plug p .nil) := fun h => hh ((hp'.within_iff t H).mpr ⟨h, hi⟩)
      exact Or.inr ⟨p, t, ⟨hp', ho⟩, ht, rfl⟩
    exact Or.inl ⟨p, t, hp', ⟨ht, hi⟩, rfl⟩
  have hv : mass C * hitMass y ≤ charge x H / 4 * hitMass x := by
    rw [← amount_hit_zero y, ← joined_product (fun p (h : C p) => h.1) (fun _ h => h)]
    refine le_trans (amount_mono ?_) (outside_le (by omega) hH)
    rintro _ ⟨p, t, hc, _, rfl⟩ ht
    exact hc.2 ((hc.1.within_iff _ _).mp ht).1
  have h₀ := lift_bound right hy.le (show y ≤ x by omega)
    (fun t (ht : outside P y H t) => hp _ ht.1) he
  have h₁ : amount (joined C P) ≤ a * (charge x H / 4 * hitMass x) := by
    rw [joined_product (fun p (h : C p) => h.1) hp]
    exact (mul_le_mul_of_nonneg_left ha (mass_nonneg C)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hv ha'))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (charge_step hy hx H) ha') (hit_nonneg x)
  exact hu.trans ((add_le_add (h₀.trans h₂) h₁).trans_eq (by ring))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
