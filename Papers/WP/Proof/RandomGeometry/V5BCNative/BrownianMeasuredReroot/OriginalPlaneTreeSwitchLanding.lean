import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchInterior

/-! Locate the minimum inside the slot and extend the estimate to the whole path. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem ReverseTree.slot_floor (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hx : floorLabel v x < x) :
    ∃ k, A < k ∧ k < A + 2 * v.numNodes ∧ C.label (C.corner k) = floorLabel v x := by
  obtain ⟨he, he'⟩ := (ht.region _).endpoints hx
  obtain ⟨_, m, hm, q, rfl, _⟩ := h
  have hz := floor_shift (originalPlaneSpatialTree q) 0 x
  rw [zero_add] at hz
  have hs := Tracks.wallSlot hm q ht le_rfl
    (show floorLabel (originalPlaneSpatialTree q) 0 + x < floorLabel (originalPlaneSpatialTree q) x
      + 1 by omega)
  obtain ⟨i, hi, hh⟩ := hs.2.2.2
  rw [← hs.2.1 _ hi] at hh
  rw [original_size] at he' ⊢
  have h₁ : A + i ≠ A := fun h => (he.not_ge (by rw [← h]; omega))
  have h₂ : A + i ≠ A + 2 * m := fun h => (he'.not_ge (by rw [← h]; omega))
  have hf := ht.floor (Nat.le_add_right A i) (by rw [original_size]; omega)
  exact ⟨A + i, by omega, by omega, by omega⟩

theorem Via.extend (hp : LowCrossing C E a b P low high s t)
    (hc : C.successorGraph.Connected) (hu : u ≤ w) (hw : w ≤ P)
    (h : Via C (s u) l (s w) (w - u + B)) : Via C (s 0) l (s P) (P + B) := by
  have hh := through_portion (l := l) (r := l) (B := B) hp hc hu hw
  simpa only [SimpleGraph.dist_self, add_zero, Via] using
    hh (by simpa only [SimpleGraph.dist_self, add_zero, Via] using h)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
