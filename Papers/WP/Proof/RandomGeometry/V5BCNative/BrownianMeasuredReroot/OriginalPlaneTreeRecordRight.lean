import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordFront

/-! A route reaching the residual forest must have passed the first
child. For a locked entrance a neutral first child may block it. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A N : ℕ} {s t : ℕ → ℕ} {x cap : ℤ}
  {l r : Forest} {i : Fin 3} {q : Site} {locked : Bool}

theorem Region.children (hr : Region c a b cap A (.node i l r) x) (hp : cap < x) :
    Region c a b cap (A + 1) l (offspring x i) ∧
    Region c a b cap (A + 1 + 2 * l.numNodes + 1) r x := by
  change Region c a b cap A (Width.graft .nil i l r) x at hr
  simpa only [BinaryTree.numNodes, Nat.mul_zero, Nat.add_zero] using hr.graft hp

theorem Entry.sibling {j : ℕ} (h : Entry A (.node i l r) x locked j) :
    Entry (A + 1 + 2 * l.numNodes + 1) r x false j := by
  rcases h with h | ⟨_, h⟩
  · exact Or.inl (by omega)
  rcases h.root_split with h | h
  · exact Or.inl (by omega)
  exact Or.inr ⟨rfl, h⟩

theorem Entry.before {j : ℕ} (he : Entry A (.node i l r) x locked j)
    (h : j < A + 1 + 2 * l.numNodes + 1) : j ≤ A := by
  rcases he with hj | ⟨_, hj⟩
  · exact hj.le
  rcases hj.root_split with hh | hh
  · exact hh.le
  exact (h.not_ge hh.bounds.1).elim

theorem right_endpoint (hp : cap < x) (hr : Region c a b cap A (.node i l r) x)
    (h : Travel c E a b cap N s t) (he : Entry A (.node i l r) x locked (t 0))
    (ht : AtSite (A + 1 + 2 * l.numNodes + 1) r x (t N) q) :
    passChild locked i x l ∧
      Endpoint c E a b (A + 1 + 2 * l.numNodes + 1) r x false q := by
  obtain ⟨h₁, h₂⟩ := hr.children hp
  refine ⟨?_, cap, N, s, t, hp, h₂, h, he.sibling, ht⟩
  intro hlocked hi htrap
  have hx : offspring x i = x := by simp [hi, offspring]
  rw [hx] at h₁
  have ho : t 0 < A := he.resolve_right fun hu => by simp [hlocked] at hu
  exact htrap hp h₁ h.1 h.2.1 h.2.2.1 (by omega) h.2.2.2 ht.bounds.1

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
