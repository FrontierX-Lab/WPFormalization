import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamMarker

/-! The charge changes exactly at a seam crossing. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N M : ℕ} {c : FiniteLabelledContour V n} {low high : ℤ}
    {i j : Fin n} {r : ℝ}

theorem Reach.descend (ht : c.target j = some i)
    (h₀ : high ≤ z c (start c)) (hb : Blocked c.contour n low high M) (hn : N ≤ M)
    (hi : Band c.contour low high (some (c.vertex i)))
    (hj : Band c.contour low high (some (c.vertex j)))
    (hs : Reach c.contour n low high N (some (c.vertex i)) r) :
    Reach c.contour n low high (N + 1) (some (c.vertex j)) (charge c (j, false) + r) := by
  have hh : z c j ≤ z c (start c) := hj.2.trans h₀
  have he := layer_of_target ht hh
  rcases target_order ht with ⟨hji, ho⟩ | ⟨hij, _⟩
  · have hl : charge c (j, false) = 0 := by simp [charge, he, hji.not_gt]
    rw [hl, zero_add]
    exact hs.prepend hj j.isLt.le i.isLt.le (by rw [c.contour_corner_fin])
      (by rw [c.contour_corner_fin]) (Or.inl ho)
  have hl : charge c (j, false) = 1 := by simp [charge, he, hij]
  have ha := first_side (target_first_wrap ht hij) (low := low) hi.1
  have hw := wrapped_side ht hij (low := low) hj.1 (hj.1.trans hh)
  have hr : r = 0 := hs.eq hb hn ha
  rw [hl, hr, add_zero]
  exact Reach.side hw hj

theorem Reach.ascend (ht : c.target j = some i)
    (h₀ : high ≤ z c (start c)) (hb : Blocked c.contour n low high M) (hn : N ≤ M)
    (hi : Band c.contour low high (some (c.vertex i)))
    (hj : Band c.contour low high (some (c.vertex j)))
    (hs : Reach c.contour n low high N (some (c.vertex j)) r) :
    Reach c.contour n low high (N + 1) (some (c.vertex i)) (charge c (j, true) + r) := by
  have hh : z c j ≤ z c (start c) := hj.2.trans h₀
  have he := layer_of_target ht hh
  rcases target_order ht with ⟨hji, ho⟩ | ⟨hij, _⟩
  · have hl : charge c (j, true) = 0 := by simp [charge, he, hji.not_gt]
    rw [hl, zero_add]
    exact hs.prepend hi i.isLt.le j.isLt.le (by rw [c.contour_corner_fin])
      (by rw [c.contour_corner_fin]) (Or.inr ho)
  have hl : charge c (j, true) = -1 := by simp [charge, he, hij]
  have ha := first_side (target_first_wrap ht hij) (low := low) hi.1
  have hw := wrapped_side ht hij (low := low) hj.1 (hj.1.trans hh)
  have hr : r = 1 := hs.eq hb hn hw
  rw [hl, hr, neg_add_cancel]
  exact Reach.side ha hi

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
