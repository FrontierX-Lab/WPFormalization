import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortMatch

/-! The embedded subtree estimate in terms of its actual labels and corner interval. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A : ℕ} {x D : ℤ}
    {v : Forest} {H Q B M N P l r : ℕ} {s t : ℕ → ℕ}

theorem ReverseTree.cost (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hq' : Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : Inside C A (2 * v.numNodes) P s t)
    (hs : Landing C A (floorLabel v x - 1 + M) (s 0))
    (he : C.label (C.corner (t P)) = floorLabel v x + N)
    (hmin : ∀ j, t P ≤ j → j < A + 2 * v.numNodes →
      C.label (C.corner (t P)) ≤ C.label (C.corner j))
    (hm : M ≤ H) (hn : N ≤ H) :
    C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) + M + N ≤
      P + 1 + 2 * Q + B := by
  obtain ⟨hf, m, hm', q, rfl, hg⟩ := h
  let c := originalPlaneLabelledTreeContour hm' q
  have h₀ : z c (start c) = 0 := (z_eq c (start c)).symm.trans
    (((tracks_contour hm' q).region 0).first)
  have heq : c.contour.minimum = floorLabel (originalPlaneSpatialTree q) 0 :=
    le_antisymm (minimum_le_floor hm' q) (floor_le_minimum hm' q)
  have hx : floorLabel (originalPlaneSpatialTree q) x = c.contour.minimum + x := by
    rw [heq, ← floor_shift, zero_add]
  have hz (d : ℕ) : c.contour.pointedLabel none + d + x =
      floorLabel (originalPlaneSpatialTree q) x - 1 + d := by
    rw [CyclicLabelledContour.pointedLabel, hx]
    omega
  rw [original_size, ← originalPlaneSpatialContour_duration q] at hr hp hmin
  rw [← hz] at hl hr hs
  have he' : C.label (C.corner (t P)) = c.contour.pointedLabel none + N + 1 + x := by
    rw [he, hx, CyclicLabelledContour.pointedLabel]
    omega
  have hdeep : c.contour.minimum ≤ -2 * (H : ℤ) := heq.trans_le (hf.trans (by omega))
  exact (window_original hm' q ht hu).cost hc hg h₀ hq hq' hdeep hl hr hp hs he' hmin hm hn

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
