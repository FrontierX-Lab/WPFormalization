import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentRegion

/-! The event that all tests fail contains every first-hit tree without
a protected deep interval to the right of the first hit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

def DeepInterval {V : Type} (c : CyclicLabelledContour V) (E : ℕ) (b : ℤ) : Prop :=
  ∃ u v, u < v ∧ v ≤ E ∧ (∃ i < u, c.label (c.corner i) ≤ 0) ∧
    (∃ i, u ≤ i ∧ i ≤ v ∧ c.label (c.corner i) ≤ -100 * b) ∧
      Shield c E 0 E u v (-40 * b) (b / 2) (100 * b.toNat)

variable {V : Type} {c : CyclicLabelledContour V}
  {E A K : ℕ} {t : Forest} {x b : ℤ}

def Placement (c : CyclicLabelledContour V) (E K : ℕ) (b : ℤ) : Prop :=
  ∃ (A : ℕ) (x : ℤ) (i : Fin 3) (l r : Forest), 2 * b < x ∧ x ≤ 4 * b ∧
    (∀ j < A, 0 < c.label (c.corner j)) ∧
    Region c 0 E (2 * b) A (.node i l r) x ∧
    floorLabel l (offspring x i) ≤ 0 ∧ success K x r

theorem Placement.deep (hK : 0 < K) (hb : 0 < b) (h : Placement c E K b) :
    DeepInterval c E b := by
  obtain ⟨A, x, i, l, r, hx, hu, _, hg, ht, hs⟩ := h
  change Region c 0 E (2 * b) A (Width.graft .nil i l r) x at hg
  obtain ⟨h₁, h₂⟩ := hg.graft hx
  obtain ⟨hh, hd⟩ := h₂.success hK hb hx hu hs
  obtain ⟨j, _, hj, he⟩ := h₁.2.2.1.attains
  have hsize : 0 < r.numNodes := by
    cases r with
    | nil =>
      obtain ⟨k, hk, hk', hk''⟩ := hd
      have ha := h₂.2.2.1.floor hk hk'
      rw [floorLabel] at ha
      omega
    | node => rw [BinaryTree.numNodes]; omega
  exact ⟨_, _, by omega, h₂.2.1, ⟨j, by omega, he.trans_le ht⟩, hd, hh⟩

theorem Region.place (hb : 0 < b) (h : Region c 0 E (2 * b) A t x)
    (hf : floorLabel t x ≤ 0) (hp : ∀ j < A, 0 < c.label (c.corner j))
    (hn : ¬Placement c E K b) :
    survives (localTest (failure K) b) (2 * b) t x := by
  induction t generalizing A x with
  | nil => exact hf
  | node i l r hl hr =>
    rw [survives]
    split
    · exact hf
    next hx =>
      have hx' : 2 * b < x := lt_of_not_ge hx
      have hg : Region c 0 E (2 * b) A (Width.graft .nil i l r) x := h
      obtain ⟨h₁, h₂⟩ := hg.graft hx'
      have ht' : ∀ j < A + 2 * (BinaryTree.nil : Forest).numNodes + 1,
          0 < c.label (c.corner j) := by
        intro j hj
        rw [BinaryTree.numNodes] at hj
        rcases lt_or_ge j A with hj' | hj'
        · exact hp _ hj'
        rw [show j = A by omega]
        exact lt_trans (by omega) (h.endpoints hx').1
      rcases le_or_gt (floorLabel l (offspring x i)) 0 with ht | ht
      · exact Or.inl ⟨hl h₁ ht ht', fun hu hs => hn ⟨A, x, i, l, r, hx', hu, hp, h, ht, hs⟩⟩
      rw [floorLabel] at hf
      refine Or.inr ⟨ht, hr h₂ (by omega) ?_⟩
      intro j hj
      by_cases hj' : j < A + 2 * (BinaryTree.nil : Forest).numNodes + 1
      · exact ht' _ hj'
      exact ht.trans_le (h₁.2.2.1.floor (by omega) (by omega))

theorem Tracks.no_place (h : Tracks c 0 (sites t x)) (hE : 2 * t.numNodes = E)
    {B : ℤ} (hB : 0 < B) {k : ℕ} (hf : floorLabel t x ≤ 0)
    (hn : ∀ i < k, ¬Placement c E K (layer B i)) :
    stopped (failure K) B k x t := by
  refine ⟨hf, ?_⟩
  intro i hi
  have hg := h.region (2 * layer B i)
  rw [Nat.zero_add, hE] at hg
  exact hg.place (layer_pos hB i) hf (fun _ h => (Nat.not_lt_zero _ h).elim) (hn _ hi)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
