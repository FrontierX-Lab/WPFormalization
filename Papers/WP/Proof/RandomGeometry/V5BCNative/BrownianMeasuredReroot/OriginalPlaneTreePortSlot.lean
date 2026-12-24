import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortLanding

/-! The actual contour of a subtree records both the labels and its vertex fibres. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

def Window (C : CyclicLabelledContour U) (A : ℕ) (shift : ℤ)
    (c : FiniteLabelledContour V n) : Prop :=
  (∀ i ≤ n, C.label (C.corner (A + i)) = c.contour.label (c.contour.corner i) + shift) ∧
  (∀ i ≤ n, ∀ j ≤ n, C.corner (A + i) = C.corner (A + j) ↔
    c.contour.corner i = c.contour.corner j)

def send (C : CyclicLabelledContour U) (A : ℕ) (c : FiniteLabelledContour V n) :
    Option V → Option U
  | none => none
  | some x => some (C.corner (A + (Classical.choose (c.visits x)).val))

theorem Window.label (h : Window C A shift c) (i : Fin n) :
    C.label (C.corner (A + i.val)) = z c i + shift := by
  rw [h.1 _ i.isLt.le, z_eq]

theorem Window.send_vertex (h : Window C A shift c) (i : Fin n) :
    send C A c (vertex c i) = some (C.corner (A + i.val)) := by
  let j := Classical.choose (c.visits (c.vertex i))
  have hj : c.vertex j = c.vertex i := Classical.choose_spec (c.visits (c.vertex i))
  refine congrArg some ((h.2 _ j.isLt.le _ i.isLt.le).mpr ?_)
  rw [c.contour_corner_fin, c.contour_corner_fin, hj]

theorem Window.bottom (h : Window C A shift c) :
    C.minimum ≤ c.contour.minimum + shift := by
  obtain ⟨v, hv⟩ := c.contour.minimum_attained
  obtain ⟨k, rfl⟩ := c.visits v
  have hk : z c k = c.contour.minimum := hv
  exact (C.minimum_le (C.corner (A + k.val))).trans_eq
    ((h.label k).trans (congrArg (· + shift) hk))

theorem Window.end_label (h : Window C A shift c) :
    C.label (C.corner (A + n)) = z c (start c) + shift := by
  have hv : c.contour.corner (0 + n) = c.contour.corner 0 := c.contour.periodic 0
  rw [Nat.zero_add] at hv
  rw [h.1 _ le_rfl, hv]
  exact congrArg (· + shift) (z_eq c (start c))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
