import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitCost

/-! Multiple returns before and after a complete passage do not increase the error. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem Passage.detour (g : Passage A (2 * v.numNodes) P s t u w)
    (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hi : InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H) (s (u + 1)))
    (ho : InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H) (s (w + 1))) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s P))) ≤ P + B := by
  have he := g.cost h ht hu hc hq hq' hd hl hr hp hi ho
  apply through_portion hp hc (u := u + 1) (w := w + 1) (g.1.trans (Nat.le_succ _)) g.2.1
  rwa [Nat.succ_sub_succ_eq_sub]

theorem ReverseTree.detour (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 2 ≤ Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hb : A + 2 * v.numNodes ≤ E) (hpr : ProtectedSlot A (2 * v.numNodes) P s t)
    (hlo : floorLabel v x - 1 + Q ≤ low) (hhi : high ≤ floorLabel v x - 1 + H) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s P))) ≤ P + B := by
  obtain ⟨u, w, g⟩ := h.passage ht hb (by omega) hp hpr
  have hi (j : ℕ) (hj : j ≤ P) :
      InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H) (s j) := by
    obtain ⟨_, _, _, h₁, h₂⟩ := hp.2.2.1 j hj
    exact ⟨hlo.trans h₁, h₂.trans hhi⟩
  exact g.detour h ht hu hc (by omega) hq' hd hl hr hp (hi _ (g.1.trans g.2.1.le)) (hi _ g.2.1)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
