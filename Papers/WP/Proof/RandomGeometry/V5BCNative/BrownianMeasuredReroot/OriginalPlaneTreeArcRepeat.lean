import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcLink

/-! Once the descent has gone far enough, all copies of the current
vertex belong to one component at the prescribed lower level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {x d z : ℤ} {i j A N : ℕ} {v : V}

theorem linked_from_origin (hij : i ≤ j) (hj : j ≤ c.size)
    (hi' : c.corner i = v) (hj' : c.corner j = v) (ha : A < c.size)
    (h : ∀ a k b, A ≤ a → a ≤ k → k ≤ b → b ≤ A + c.size →
      c.corner a = v → c.corner b = v → x ≤ c.label (c.corner k)) : linked c x i j := by
  rcases le_or_gt A i with h₁ | h₁
  · exact linked_direct hij fun k hk hk' => h i k j h₁ hk hk' (by omega) hi' hj'
  rcases le_or_gt j A with h₂ | h₂
  · refine linked_direct hij ?_
    intro k hk hk'
    rw [← c.periodic k]
    exact h (i + c.size) _ (j + c.size) (by omega) (by omega) (by omega) (by omega)
      (by rw [c.periodic, hi']) (by rw [c.periodic, hj'])
  refine linked_wrap i j ?_
  intro k hk hk'
  have hs := h j
  have he : c.corner (i + c.size) = v := (c.periodic i).trans hi'
  rcases hk' with h' | h'
  · rw [← c.periodic k]
    exact hs _ _ h₂.le (by omega) (by omega) (by omega) hj' he
  exact hs k _ h₂.le h' (by omega) (by omega) hj' he

theorem linked_repeated (h : ¬largeRepeat c d z) (ha : A < c.size) (hn : 3 * d ≤ N)
    (γ : ℕ → Option V) (h₀ : γ 0 = some (c.corner A)) (hv : γ N = some v)
    (hd : ∀ k < N, c.Down (γ k) (γ (k + 1))) (hi : i ≤ c.size) (hj : j ≤ c.size)
    (hi' : c.corner i = v) (hj' : c.corner j = v) :
    linked c (c.label v - z) i j := by
  have ht (a k b : ℕ) (h₁ : A ≤ a) (h₂ : a ≤ k) (h₃ : k ≤ b) (h₄ : b ≤ A + c.size)
      (h₅ : c.corner a = v) (h₆ : c.corner b = v) : c.label v - z ≤ c.label (c.corner k) := by
    by_contra! h₇
    exact h ⟨A, ha, N, v, γ, hn, h₀, hv, hd, a - A, k - A, b - A,
      by omega, by omega, by omega, by rwa [Nat.add_sub_of_le h₁],
      by rwa [Nat.add_sub_of_le (by omega)], by rw [Nat.add_sub_of_le (by omega)]; exact h₇.le⟩
  rcases le_total i j with h' | h'
  · exact linked_from_origin h' hj hi' hj' ha ht
  exact (linked_from_origin h' hi hj' hi' ha ht).symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
