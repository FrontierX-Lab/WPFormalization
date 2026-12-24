import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnLimit

/-! Membership in a common component of a contour superlevel set,
tested by separating cuts through two low corners. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {x : ℤ} {i j k : ℕ}

def linked (c : CyclicLabelledContour V) (x : ℤ) (i j : ℕ) : Prop :=
  ∀ a b, a < b → b ≤ c.size → c.label (c.corner a) < x → c.label (c.corner b) < x →
    (a < i ∧ i < b ↔ a < j ∧ j < b)

theorem linked.refl (c : CyclicLabelledContour V) (x : ℤ) (i : ℕ) : linked c x i i :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem linked.symm (h : linked c x i j) : linked c x j i :=
  fun _ _ h₁ h₂ h₃ h₄ => (h _ _ h₁ h₂ h₃ h₄).symm

theorem linked.trans (h : linked c x i j) (h' : linked c x j k) : linked c x i k :=
  fun _ _ h₁ h₂ h₃ h₄ => (h _ _ h₁ h₂ h₃ h₄).trans (h' _ _ h₁ h₂ h₃ h₄)

theorem linked.mono {y : ℤ} (h : linked c x i j) (hy : y ≤ x) : linked c y i j :=
  fun _ _ h₁ h₂ h₃ h₄ => h _ _ h₁ h₂ (h₃.trans_le hy) (h₄.trans_le hy)

theorem linked_direct (hij : i ≤ j) (h : ∀ k, i ≤ k → k ≤ j → x ≤ c.label (c.corner k)) :
    linked c x i j := by
  intro a b _ _ ha hb
  have ha' : ¬(i ≤ a ∧ a ≤ j) := fun hh => ha.not_ge (h _ hh.1 hh.2)
  have hb' : ¬(i ≤ b ∧ b ≤ j) := fun hh => hb.not_ge (h _ hh.1 hh.2)
  omega

theorem linked_wrap (i j : ℕ)
    (h : ∀ k ≤ c.size, k ≤ i ∨ j ≤ k → x ≤ c.label (c.corner k)) :
    linked c x i j := by
  intro a b hab hb ha' hb'
  have ha₀ : ¬(a ≤ i ∨ j ≤ a) := fun hh => ha'.not_ge (h _ (hab.le.trans hb) hh)
  have hb₀ : ¬(b ≤ i ∨ j ≤ b) := fun hh => hb'.not_ge (h _ hb hh)
  omega

theorem linked.arcs (h : linked c x i j) (hij : i ≤ j) (hj : j ≤ c.size)
    (hi' : x ≤ c.label (c.corner i)) (hj' : x ≤ c.label (c.corner j)) :
    (∀ k, i ≤ k → k ≤ j → x ≤ c.label (c.corner k)) ∨
    (∀ k ≤ c.size, k ≤ i ∨ j ≤ k → x ≤ c.label (c.corner k)) := by
  by_contra! hh
  obtain ⟨⟨a, ha, ha', ha₀⟩, b, hb, hb', hb₀⟩ := hh
  have hn : i ≠ a := by rintro rfl; omega
  have hn' : j ≠ a := by rintro rfl; omega
  have hm : i ≠ b := by rintro rfl; omega
  have hm' : j ≠ b := by rintro rfl; omega
  rcases hb' with h' | h'
  · have := h b a (by omega) (by omega) hb₀ ha₀
    omega
  have := h a b (by omega) hb ha₀ hb₀
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
