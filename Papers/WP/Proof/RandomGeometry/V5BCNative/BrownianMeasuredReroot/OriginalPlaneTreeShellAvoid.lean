import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellTail

/-! A lower bound conditional on any collection of bounded terminal
subtrees gives a contraction even when the terminal subtree is unbounded. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def chance (right : Bool) (y x : ℤ) (G : Forest → Prop) (b : ℝ) : Prop :=
  ∀ P : Forest → Prop, (∀ t, P t → hit y t) → (∀ t, P t → within y x t) →
    b * amount (extension right y x P) ≤
      amount (fun t => extension right y x P t ∧ G t)

def reject (right : Bool) (y x : ℤ) (P G : Forest → Prop) (t : Forest) : Prop :=
  extension right y x P t ∧ ¬G t

def barrierBound (P : Forest → Prop) (y : ℤ) (a : ℝ) : Prop :=
  (∀ t, P t → hit y t) ∧ amount P ≤ a * hitMass y ∧
    ∀ H : ℤ, 2 * y ≤ H → amount (outside P y H) ≤ a * charge y H * hitMass y

variable {x y : ℤ} {right : Bool} {P G : Forest → Prop} {a b : ℝ}

theorem initial_bound (hy : 0 < y) : barrierBound (hit y) y 1 := by
  refine ⟨fun _ h => h, by rw [amount_hit_zero, one_mul], ?_⟩
  intro H hH
  refine (amount_mono (fun t (h : outside (hit y) y H t) => h.2)).trans
    ((outside_le hy hH).trans ?_)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [charge_nonneg y H]) (hit_nonneg _)

private theorem rejection (hp : ∀ t, P t → hit y t) (hc : chance right y x G b) :
    amount (reject right y x P G) + b * amount (extension right y x (inside P y x)) ≤
      amount (extension right y x P) := by
  have h := hc (inside P y x) (fun t ht => hp t ht.1) (fun _ ht => ht.2)
  refine (add_le_add_right h _).trans ?_
  rw [amount_disjoint (fun _ ht hh => ht.2 hh.2)]
  apply amount_mono
  rintro t (ht | ⟨⟨p, u, hp', hu, rfl⟩, _⟩)
  · exact ht.1
  exact ⟨p, u, hp', hu.1, rfl⟩

private theorem cost_split (right : Bool) (x : ℤ) (hp : ∀ t, P t → hit y t) :
    amount (extension right y x (inside P y x)) + amount (extension right y x (outside P y x)) =
      amount (extension right y x P) := by
  rw [extension_mass right x (fun t (ht : inside P y x t) => hp _ ht.1),
    extension_mass right x (fun t (ht : outside P y x t) => hp _ ht.1),
    extension_mass right x hp, ← mul_add, split_mass]

theorem reject_bound (hy : 0 < y) (hx : 32 * y ≤ x) (hp : barrierBound P y a)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : chance right y x G b) :
    barrierBound (reject right y x P G) x (a * (1 - b / 2)) := by
  refine ⟨fun _ ht => extension_hit hp.1 ht.1, ?_, ?_⟩
  · have h₀ := lift_bound right hy.le (show y ≤ x by omega) hp.1 hp.2.1
    have h₁ := lift_bound right hy.le (show y ≤ x by omega)
      (fun t (ht : outside P y x t) => hp.1 _ ht.1) (hp.2.2 x (by omega))
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (charge_le hy hx) ha) (hit_nonneg x))
    have hh := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hb')
    have he := mul_le_mul_of_nonneg_left h₂ hb
    have h' := mul_le_mul_of_nonneg_left (cost_split right x hp.1).ge hb
    linarith only [rejection hp.1 hc, hh, he, h', mul_nonneg
      (mul_nonneg ha hb) (hit_nonneg x)]
  intro H hH
  have hu := tail_bound right hy (by omega : 2 * y ≤ x) hH hp.1 hp.2.1 ha
    (hp.2.2 H (by omega))
  refine (amount_mono (fun t (ht : outside (reject right y x P G) x H t) =>
    show outside (extension right y x P) x H t from ⟨ht.1.1, ht.2⟩)).trans (hu.trans ?_)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show 1 / 2 ≤ 1 - b / 2 by linarith) ha) (charge_nonneg x H)
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (hit_nonneg _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
