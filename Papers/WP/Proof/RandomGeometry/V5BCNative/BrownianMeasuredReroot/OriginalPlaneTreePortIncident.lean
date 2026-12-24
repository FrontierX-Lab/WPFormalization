import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortForest

/-! Entering and leaving on opposite sides permits a detour through the lower two records. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A : ℕ} {x D : ℤ}
    {v : Forest} {H Q B M N P l r : ℕ} {s t : ℕ → ℕ}

theorem incident_landing {u j : ℕ} (hu : u ≤ A) (hj : A ≤ j) (he : C.IsSuccessorCorner u j) :
    Landing C A (C.label (C.corner j)) j := by
  refine ⟨hj, rfl, ?_⟩
  intro k hk hk'
  have hh := he.2.1
  rcases (hu.trans hk).eq_or_lt with h | h
  · rw [← h]
    omega
  have := he.2.2 _ h hk'
  omega

theorem ReverseTree.incident (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : Inside C A (2 * v.numNodes) P s t)
    {u w : ℕ} (hi : u ≤ A) (ho : A + 2 * v.numNodes ≤ w)
    (hs : C.IsSuccessorCorner u (s 0)) (he : C.IsSuccessorCorner (t P) w)
    (hs' : C.label (C.corner (s 0)) = floorLabel v x - 1 + M)
    (he' : C.label (C.corner w) = floorLabel v x - 1 + N)
    (hm : M ≤ H) (hn : N ≤ H) (hm' : Q ≤ M) (hn' : Q ≤ N) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner w)) ≤ P + 1 + B := by
  obtain ⟨_, _, _, hv, _⟩ := hp.1 P le_rfl
  have ha := incident_landing hi (hp.1 0 (Nat.zero_le _)).1 hs
  have hb := incident_landing hv.le ho he
  rw [hs'] at ha
  rw [he'] at hb
  have hl' := ha.dist hl
  have hr' := hr.dist hb
  rw [add_sub_add_left_eq_sub, abs_of_nonneg (by omega)] at hl'
  rw [add_sub_add_left_eq_sub, abs_of_nonpos (by omega)] at hr'
  have hmin (j : ℕ) (ha : t P ≤ j) (hb : j < A + 2 * v.numNodes) :
      C.label (C.corner (t P)) ≤ C.label (C.corner j) := by
    rcases ha.eq_or_lt with rfl | h'
    · exact le_rfl
    exact he.2.2 j h' (hb.trans_le ho)
  have hw : C.label (C.corner (t P)) = floorLabel v x + N := by have := he.2.1; omega
  have := h.cost ht hu hc hq hq' hd hl hr hp ha hw hmin hm hn
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
