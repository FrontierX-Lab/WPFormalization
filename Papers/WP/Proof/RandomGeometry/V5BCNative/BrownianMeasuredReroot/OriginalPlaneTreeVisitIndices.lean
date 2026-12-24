import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortIncident

/-! The first exit on the right and last visit on the left isolate a single passage. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

def Passage (A n P : ℕ) (s t : ℕ → ℕ) (u w : ℕ) : Prop :=
  u + 1 ≤ w ∧ w < P ∧ t u ≤ A ∧ A + n ≤ s (w + 1) ∧
    ∀ j, u < j → j ≤ w → (A < s j ∧ s j < A + n) ∧ (A < t j ∧ t j < A + n)

theorem ReverseTree.passage (h : ReverseTree H Q B D v) (ht : Tracks C A (sites v x))
    (hb : A + 2 * v.numNodes ≤ E) (hf : floorLabel v x < low)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hu : ProtectedSlot A (2 * v.numNodes) P s t) :
    ∃ u w, Passage A (2 * v.numNodes) P s t u w := by
  obtain ⟨_, m, hm, q, rfl, _⟩ := h
  rw [original_size] at hb hp hu ⊢
  have hx := floor_shift (originalPlaneSpatialTree q) 0 x
  rw [zero_add] at hx
  have hs := Tracks.wallSlot hm q ht hb (hx.symm.trans_lt hf)
  exact hs.indices hp hu le_rfl le_rfl (by omega)

theorem slot_of_region (h : Region C a b cap A v x) (hx : cap < x) (hh : high ≤ cap)
    (hi : InStrip a b P s t) (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t) :
    ProtectedSlot A (2 * v.numNodes) P s t := by
  obtain ⟨h₁, h₂⟩ := h.endpoints hx
  intro j hj
  obtain ⟨ha, hb, hc, hd⟩ := hi j hj
  obtain ⟨_, _, he, _, hl⟩ := hp.2.2.1 j hj
  exact Anchor.swap hh h.2.2.2.1 h.2.2.2.2 h₁ h₂ _ _ ha hb hc hd he hl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
