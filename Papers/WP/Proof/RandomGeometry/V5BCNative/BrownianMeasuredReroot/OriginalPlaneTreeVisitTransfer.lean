import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitDetour

/-! A protected region in the parent forces the two chosen boundary points at constant cost. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem ReverseTree.detour_region (h : ReverseTree H Q B D v)
    (ht : Region C a b cap A v x) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 2 ≤ Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hi : InStrip a b P s t) (hb : b ≤ E) (hx : cap < x) (hh : high ≤ cap)
    (hlo : floorLabel v x - 1 + Q ≤ low) (hhi : high ≤ floorLabel v x - 1 + H) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s P))) ≤ P + B := by
  exact h.detour ht.2.2.1 hu hc hq hq' hd hl hr hp (ht.2.1.trans hb)
    (slot_of_region ht hx hh hi hp) hlo hhi

theorem detour_first (hc : C.successorGraph.Connected) (h :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s P))) ≤ P + B) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner (s P))) ≤ P + B := by
  have := hc.dist_triangle (u := some (C.corner l)) (v := some (C.corner r))
    (w := some (C.corner (s P)))
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
