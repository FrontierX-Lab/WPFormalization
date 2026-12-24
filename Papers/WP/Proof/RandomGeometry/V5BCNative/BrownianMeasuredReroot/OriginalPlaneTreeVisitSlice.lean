import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitInside

/-! Only the entrance and exit heights of the selected passage matter for the bound. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

def InRange (C : CyclicLabelledContour U) (lo hi : ℤ) (i : ℕ) : Prop :=
  lo ≤ C.label (C.corner i) ∧ C.label (C.corner i) ≤ hi

theorem Passage.cost (g : Passage A (2 * v.numNodes) P s t u w)
    (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hi : InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H) (s (u + 1)))
    (ho : InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H) (s (w + 1))) :
    C.successorGraph.dist (some (C.corner (s (u + 1)))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s (w + 1)))) ≤ w - u + B := by
  let m (j : ℕ) := (C.label (C.corner (s (j + 1))) - (floorLabel v x - 1)).toNat
  have hm (j : ℕ) (hj : InRange C (floorLabel v x - 1 + Q) (floorLabel v x - 1 + H)
      (s (j + 1))) :
      C.label (C.corner (s (j + 1))) = floorLabel v x - 1 + m j ∧ Q ≤ m j ∧ m j ≤ H := by
    unfold m
    unfold InRange at hj
    omega
  obtain ⟨h₁, h₂, h₃⟩ := hm u hi
  obtain ⟨h₄, h₅, h₆⟩ := hm w ho
  have he := g.exit hp
  have hw := g.1
  have hf : C.IsSuccessorCorner (t (u + 1 + (w - (u + 1)))) (s (w + 1)) := by
    rwa [Nat.add_sub_of_le hw]
  have hg := h.incident ht hu hc hq hq' hd hl hr (g.inside hp) g.2.2.1 g.2.2.2.1
    (g.enter hp) hf h₁ h₄ h₃ h₆ h₂ h₅
  rw [show w - u = w - (u + 1) + 1 by omega]
  exact hg

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
