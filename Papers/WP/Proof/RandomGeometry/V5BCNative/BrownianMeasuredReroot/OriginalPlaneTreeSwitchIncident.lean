import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchLanding

/-! Starting on only one high side suffices even for repeated visits and low exits. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open private WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.select_indices from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSlot

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

def HighSide (C : CyclicLabelledContour U) (right : Bool) (A T Q P : ℕ) (m : ℤ)
    (s t : ℕ → ℕ) : Prop :=
  if right then ∀ j ≤ P, T ≤ s j → m - 1 + 2 * Q ≤ C.label (C.corner (s j))
  else ∀ j ≤ P, t j ≤ A → m + Q ≤ C.label (C.corner (t j))

theorem HighSide.passage {right : Bool}
    (h : HighSide C right A (A + n) Q P cap s t)
    (hp : LowCrossing C E A (A + n) P low high s t) (hu : ProtectedSlot A n P s t)
    (hf : ∃ k, A < k ∧ k < A + n ∧ C.label (C.corner k) = cap) (hq : 0 < Q) :
    ∃ i m, Passage A n P s t i m := by
  obtain ⟨k, hk, hk', he⟩ := hf
  have hj (j : ℕ) (hj : j < P) (hl : s j ≤ A) (hr : A + n ≤ s (j + 1)) : False := by
    have hx := (hu j hj.le).1.mp hl
    rcases hp.2.2.2 _ hj with ht | ht
    · have hs := ht.2.2 k (hx.trans_lt hk) (hk'.trans_le hr)
      have ht' := ht.2.1
      unfold HighSide at h
      split at h
      · have := h (j + 1) hj hr
        omega
      have := h j hj.le hx
      omega
    have := ht.1
    omega
  obtain ⟨i, m, him, hm, hi, hd, hu'⟩ :=
    WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.select_indices hp.1
    ((hu P le_rfl).2.mpr hp.2.1) (by omega) hj
  refine ⟨i, m, him, hm, (hu i (by omega)).1.mp hi, hd, ?_⟩
  intro j hij hjm
  have hh := hu' j hij hjm
  obtain ⟨h₁, h₂⟩ := hu j (hjm.trans hm.le)
  exact ⟨hh, lt_of_not_ge (fun he => hh.1.not_ge (h₁.mpr he)),
    lt_of_not_ge (fun he => hh.2.not_ge (h₂.mpr he))⟩

theorem ReverseTree.via_side {right : Bool} (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hQ : 2 * Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hh : high ≤ floorLabel v x - 1 + H) (hx : floorLabel v x < x)
    (hs : HighSide C right A (A + 2 * v.numNodes) Q P (floorLabel v x) s t)
    (hb : ProtectedSlot A (2 * v.numNodes) P s t) :
    Via C (s 0) (if right then r else l) (s P) (P + B) := by
  obtain ⟨u, w, g⟩ := hs.passage hp hb (h.slot_floor ht hx) hq
  have he := g.one_sided h ht hu hc hq hQ hd hl hr hp hh
  have hg := g.1
  have hf := g.2.1
  apply Via.extend hp hc (u := u + 1) (w := w + 1) (by omega) hf
  rw [Nat.succ_sub_succ_eq_sub]
  unfold HighSide at hs
  cases right
  · exact he.1 (hs _ (by omega) g.2.2.1)
  · exact he.2 (hs _ hf g.2.2.2.1)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
