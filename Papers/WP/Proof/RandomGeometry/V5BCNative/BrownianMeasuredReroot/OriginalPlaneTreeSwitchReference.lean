import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchPrice

/-! Bounds for paths with unequal boundary endpoints in the larger graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}
variable {U : Type} {C : CyclicLabelledContour U} {A x w P : ℕ} {shift : ℤ}

def Local (C : CyclicLabelledContour U) (A : ℕ) (c : FiniteLabelledContour V n)
    (shift : ℤ) (h u : ℕ) : Prop :=
  Landing C A (c.contour.pointedLabel none + h + shift) u

theorem Window.cross_bottom (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hl : Local C A c shift M x) (hr : Local C (A + n) c shift N w) :
    C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) ≤ M + N := by
  unfold Local at hl hr
  rw [CyclicLabelledContour.pointedLabel] at hl hr
  have hx : c.contour.minimum ≤ z c (start c) := c.contour.minimum_le _
  rcases h.bottom.eq_or_lt with he | he
  · have hl' := C.successorGraph_dist_point (C.corner x)
    have hr' := C.successorGraph_dist_point (C.corner w)
    rw [hl.2.1, he] at hl'
    rw [hr.2.1, he] at hr'
    have ht := hc.dist_triangle (u := some (C.corner x)) (v := none)
      (w := some (C.corner w))
    rw [SimpleGraph.dist_comm (u := none)] at ht
    omega
  let y := c.contour.minimum - 1 + shift
  obtain ⟨u, hu⟩ := landing_exists (show C.minimum ≤ y by unfold y; omega)
    (A := A + n) (by rw [h.end_label]; unfold y; omega)
  have hu' : Landing C A y u := by
    refine ⟨(Nat.le_add_right _ _).trans hu.1, hu.2.1, ?_⟩
    intro k hk hk'
    rcases lt_or_ge k (A + n) with h₁ | h₁
    · let j : Fin n := ⟨k - A, by omega⟩
      have hj : A + j.val = k := Nat.add_sub_of_le hk
      have hp : c.contour.minimum ≤ z c j := c.contour.minimum_le _
      rw [← hj, h.label]
      unfold y
      omega
    exact hu.2.2 k h₁ hk'
  have h₁ := hl.dist hu'
  have h₂ := hr.dist hu
  have h₃ := hc.dist_triangle (u := some (C.corner x)) (v := some (C.corner u))
    (w := some (C.corner w))
  rw [SimpleGraph.dist_comm (u := some (C.corner u))] at h₃
  unfold y at h₁ h₂
  rw [abs_of_nonneg (by omega)] at h₁
  rw [abs_of_nonneg (by omega)] at h₂
  omega

theorem Window.cross_route (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (g : Traversal c l a j k) (ha : AtHeight c a M) (hk : AtHeight c k D)
    (hl : Local C A c shift M x) (hr : Local C (A + n) c shift N w) :
    (C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) : ℤ) ≤
      (l.length : ℤ) + 1 + |(D : ℤ) - N| := by
  obtain ⟨u, hu⟩ := h.right_exists (first_le_start hk.1)
  unfold Local at hl hr
  rw [← ha.2] at hl
  have hd := h.reach_right g.2.1 g.2.2.1 hu g.2.2.2.1 g.2.2.2.2
  rw [← hl.unique (h.first ha.1)] at hd
  have hv := hu.dist hr
  rw [hk.2, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] at hv
  have ht := hc.dist_triangle (u := some (C.corner x)) (v := some (C.corner u))
    (w := some (C.corner w))
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
