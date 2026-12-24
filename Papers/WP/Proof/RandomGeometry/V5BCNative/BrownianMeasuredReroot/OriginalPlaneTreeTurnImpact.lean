import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnMass

/-! A repeated corner enclosing a lower level persists in the unique
child containing the reached address, until that address is the root. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility
variable {V : Type} {c : CyclicLabelledContour V} {E a b A j : ℕ}
  {t l r : Forest} {x g z : ℤ} {i : Fin 3} {q : Site}

theorem AtSite.left_of (h : AtSite A (.node i l r) x j (leftSite q)) :
    AtSite (A + 1) l (offspring x i) j q := by
  rcases h.split with ⟨_, he⟩ | ⟨v, hv, he⟩ | ⟨v, _, he⟩
  · exact (separate q ([], x) he).elim
  · exact (leftSite_inj he) ▸ hv
  exact (separate q v he).elim

theorem AtSite.right_of (h : AtSite A (.node i l r) x j (rightSite q)) (hx : q.2 < x) :
    AtSite (A + 1 + 2 * l.numNodes + 1) r x j q := by
  rcases h.split with ⟨_, he⟩ | ⟨v, _, he⟩ | ⟨v, hv, he⟩
  · exact (hx.ne (congrArg Prod.snd he)).elim
  · exact (separate v q he.symm).elim
  exact (rightSite_inj he) ▸ hv

def Impact (c : CyclicLabelledContour V) (E a b A : ℕ)
    (t : Forest) (x g z : ℤ) (q : Site) : Prop :=
  DeepEnd c E a b A t x g q ∧
    ∃ i k j, i ≤ k ∧ k ≤ j ∧ AtSite A t x i q ∧ AtSite A t x j q ∧ c.label (c.corner k) ≤ -z

theorem Impact.floor (h : Impact c E a b A t 0 g z q) : floorLabel t z ≤ 0 := by
  obtain ⟨⟨_, _, _, _, _, _, hr, _⟩, i, k, j, hi, hj, hh, hu, hv⟩ := h
  have ht := hr.2.2.1.floor (hh.bounds.1.trans hi) (hj.trans hu.bounds.2)
  have hf := floor_shift t 0 z
  rw [zero_add] at hf
  omega

theorem Impact.nil (h : Impact c E a b A .nil x g z q) : x = 0 := by
  have hq := h.1.endpoint.level.2.1
  obtain ⟨_, _, _, _, _, _, ht, _, _⟩ := h
  have hv := ht.bounds
  rw [BinaryTree.numNodes] at hv
  have he : q = ([], x) := ht.unique (by
    rw [show _ = A from le_antisymm (by omega) hv.1]
    exact AtSite.root A .nil x)
  rw [he] at hq
  exact hq

theorem Impact.split (h : Impact c E a b A (.node i l r) x g z q) (hx : 0 < x) :
    (∃ v, Impact c E a b (A + 1) l (offspring x i) (childGap g i) z v) ∨
    openChild x g i l ∧
      ∃ v, Impact c E a b (A + 1 + 2 * l.numNodes + 1) r x g z v := by
  have hq := h.1.endpoint.level.2.1
  obtain ⟨⟨hg, p, n, s, t, hp, hr, hs, he, ht⟩, j, k, j', hj, hj', h₁, h₂, h₃⟩ := h
  rcases ht.split with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact (hx.ne' hq).elim
  · exact Or.inl ⟨v, deep_left hg hp hr hs he hv, j, k, j', hj, hj',
      h₁.left_of, h₂.left_of, h₃⟩
  have hv' : v.2 < x := hq.trans_lt hx
  obtain ⟨hw, hz⟩ := deep_right hg hp hr hs he hv
  exact Or.inr ⟨hw, v, hz, j, k, j', hj, hj', h₁.right_of hv', h₂.right_of hv', h₃⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
