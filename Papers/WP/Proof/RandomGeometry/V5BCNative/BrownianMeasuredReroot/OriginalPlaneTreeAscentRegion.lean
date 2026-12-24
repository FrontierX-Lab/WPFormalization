import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentGain

/-! A successful residual forest gives a shield at a fixed band level.
It also contains a deep corner after the first hit in the main tree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E A K : ℕ} {t : Forest} {x b : ℤ}

theorem Tracks.attains (h : Tracks c A (sites t x)) :
    ∃ j, A ≤ j ∧ j ≤ A + 2 * t.numNodes ∧ c.label (c.corner j) = floorLabel t x := by
  induction t generalizing A x with
  | nil =>
    have he := (h 0 (by simp [sites])).1
    rw [Nat.add_zero] at he
    exact ⟨A, le_rfl, Nat.le_add_right _ _, he⟩
  | node i l r hl hr =>
    have h' : Tracks c A (sites (Width.graft .nil i l r) x) := h
    obtain ⟨h₁, h₂⟩ := (h'.region (x - 1)).graft (by omega)
    rw [floorLabel]
    rcases le_total (floorLabel l (offspring x i)) (floorLabel r x) with hle | hle
    · obtain ⟨j, hj, hj', he⟩ := hl h₁.2.2.1
      exact ⟨j, h₁.1.trans hj, hj'.trans h₁.2.1, he.trans (min_eq_left hle).symm⟩
    obtain ⟨j, hj, hj', he⟩ := hr h₂.2.2.1
    exact ⟨j, h₂.1.trans hj, hj'.trans h₂.2.1, he.trans (min_eq_right hle).symm⟩

theorem Region.success (h : Region c 0 E (2 * b) A t x)
    (hK : 0 < K) (hb : 0 < b) (hx : 2 * b < x) (hx' : x ≤ 4 * b)
    (hs : success K x t) :
    Shield c E 0 E A (A + 2 * t.numNodes) (-40 * b) (b / 2) (100 * b.toNat) ∧
      ∃ j, A ≤ j ∧ j ≤ A + 2 * t.numNodes ∧ c.label (c.corner j) ≤ -100 * b := by
  obtain ⟨R, hr, hl, hu, hw⟩ := hs
  have h₁ : 8 * x ≤ band K R := by unfold band; rw [mul_assoc]; omega
  have h₂ : x - (K : ℤ) * R ≤ 2 * b := by omega
  have hh := h.ascent le_rfl hw hK hr (by omega) (by omega) h₂ hx
  have hn : 100 * b.toNat ≤ 1024 * K * (R / 2) := by
    have ht : 2 * b.toNat < 2 * (K * R) := by omega
    have ht' := Nat.mul_le_mul_left K (show R ≤ 3 * (R / 2) by omega)
    rw [mul_left_comm K 3] at ht'
    rw [mul_assoc]
    omega
  constructor
  · intro N hN s u hi hc
    apply hh N (hN.trans hn) s u hi
    refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2⟩
    intro j hj
    obtain ⟨h₃, h₄, he, h₅, h₆⟩ := hc.2.2.1 j hj
    exact ⟨h₃, h₄, he, by omega, by omega⟩
  obtain ⟨j, hj, hj', he⟩ := h.2.2.1.attains
  have hf := hw.hits
  have ht := floor_shift t 0 x
  rw [zero_add] at ht
  exact ⟨j, hj, hj', by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
