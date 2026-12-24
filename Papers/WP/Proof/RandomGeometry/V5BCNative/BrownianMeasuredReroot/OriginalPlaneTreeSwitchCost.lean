import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchBoth

/-! One-sided estimates apply to genuine child trees with translated labels. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem ReverseTree.one_sided (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hQ : 2 * Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : Inside C A (2 * v.numNodes) P s t)
    (hs : Landing C A (floorLabel v x - 1 + M) (s 0))
    (he : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + N) w)
    (hz : C.IsSuccessorCorner (t P) w)
    (hm : M ≤ H) (hn : N ≤ H) :
    OneSided C (s 0) w l r Q M N (P + 1) B := by
  have hmin (j : ℕ) (ha : t P ≤ j) (hb : j < A + 2 * v.numNodes) :
      C.label (C.corner (t P)) ≤ C.label (C.corner j) := by
    rcases ha.eq_or_lt with rfl | h'
    · exact le_rfl
    exact hz.2.2 j h' (hb.trans_le he.1)
  obtain ⟨hf, m, hm', q, rfl, hg⟩ := h
  let c := originalPlaneLabelledTreeContour hm' q
  have h₀ : z c (start c) = 0 := (z_eq c (start c)).symm.trans
    (((tracks_contour hm' q).region 0).first)
  have heq : c.contour.minimum = floorLabel (originalPlaneSpatialTree q) 0 :=
    le_antisymm (minimum_le_floor hm' q) (floor_le_minimum hm' q)
  have hx : floorLabel (originalPlaneSpatialTree q) x = c.contour.minimum + x := by
    rw [heq, ← floor_shift, zero_add]
  have hy (d : ℕ) : c.contour.pointedLabel none + d + x =
      floorLabel (originalPlaneSpatialTree q) x - 1 + d := by
    rw [CyclicLabelledContour.pointedLabel, hx]
    omega
  rw [original_size, ← originalPlaneSpatialContour_duration q] at hr hp hmin he
  rw [← hy] at hl hr hs he
  have he' : C.label (C.corner (t P)) = c.contour.pointedLabel none + N + 1 + x := by
    have := hz.2.1
    have := he.2.1
    omega
  have hdeep : c.contour.minimum ≤ -2 * (H : ℤ) := heq.trans_le (hf.trans (by omega))
  exact (window_original hm' q ht hu).cross_both hc (originalPlaneLabelledTreePairing hm' q)
    (originalPlaneSpatialContour_duration q) (originalPlaneLabelledTree_vertex_card hm' q)
    hg h₀ hq hQ hdeep hl hr hs he hp rfl he' hmin hm hn

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
