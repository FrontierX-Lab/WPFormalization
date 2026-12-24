import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterLayer

/-! On the complement of a quantitatively small event both extremal
lines contain a successful test and are deep at the initial stop. -/

noncomputable section
set_option autoImplicit false
open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def lost (K n B s : ℕ) (U : ℤ) (k : ℕ) (x : ℤ) (t : Forest) : Prop :=
  absent K n B s U k x t ∨ ¬deep false (levels K n 0) s x t ∨ ¬deep true (levels K n 0) s x t

variable {x y U : ℤ} {s n k K B : ℕ} {t : Forest}

theorem deep_loss (right : Bool) (hy : 0 < y) (hx : y ≤ x) (s : ℕ) :
    amount (fun t => ¬deep right y s x t) ≤ 4 * s / (y : ℝ) * hitMass x := by
  refine le_trans (amount_mono ?_) (lift_bound right hy.le hx
    (fun t (h : fringe y s t) => h.1) (fringe_bound hy s))
  intro u h
  unfold deep at h
  push Not at h
  obtain ⟨p, v, hp, hv, he, hh⟩ := h
  exact ⟨p, v, hp, ⟨hv, hh⟩, he⟩

theorem lost_constants (hK : 10 ^ 100 ≤ K) :
    ∃ (B : ℕ) (U : ℤ) (c : ℝ), 5000000 ≤ U ∧ 0 < c ∧ c < 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ (s k : ℕ) (x : ℤ), s ≤ K * n → levels K n k ≤ x →
      amount (lost K n B s U k x) ≤
        (2 * c ^ k + 8 * s / (K * n : ℝ)) * hitMass x := by
  obtain ⟨B, U, c, hU, hc, hc', he⟩ := shelter_constants hK
  refine ⟨B, U, c, hU, hc, hc', ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn' s k x hs hx
  have hK₀ : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have h₀ : 0 < levels K n 0 := by unfold levels stepHeight; positivity
  have h₁ : levels K n 0 ≤ x :=
    (Int.ofNat_le.mpr (stepHeight_mono K n (Nat.zero_le k))).trans hx
  have hh := amount_union (R := fun t => ¬deep false (levels K n 0) s x t ∨
      ¬deep true (levels K n 0) s x t) (P := fun t => ¬deep false (levels K n 0) s x t)
    (Q := fun t => ¬deep true (levels K n 0) s x t) (fun _ h => h)
  have h₃ := hh.trans (add_le_add (deep_loss false h₀ h₁ s) (deep_loss true h₀ h₁ s))
  refine le_trans ?_ ((add_le_add (hn s k x hs hx) h₃).trans_eq ?_)
  · exact amount_union (fun _ h => h)
  simp only [levels, stepHeight, pow_zero, mul_one]
  push_cast
  ring

theorem lost_compl (h : ¬lost K n B s U k x t) (ht : hit x t) (right : Bool) :
    deep right (levels K n 0) s x t ∧ ∃ i < k, ∃ (p : Frames) (u : Forest),
      valid right (levels K n (i + 1)) x p ∧ plug p u = t ∧ stages K n B s U right i u := by
  unfold lost absent at h
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := (not_or.mp h).imp not_or.mp not_or.mp
  have hd : deep right (levels K n 0) s x t := by
    cases right
    · exact not_not.mp h₂
    exact not_not.mp h₃
  refine ⟨hd, ?_⟩
  by_contra hn
  have he : misses right (levels K n) (stages K n B s U right) k x t :=
    ⟨ht, fun i hi p u hp _ he hu => hn ⟨i, hi, p, u, hp, he, hu⟩⟩
  cases right
  · exact h₀ he
  exact h₁ he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
