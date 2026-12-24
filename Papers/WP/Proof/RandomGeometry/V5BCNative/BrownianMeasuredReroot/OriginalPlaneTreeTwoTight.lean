import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoEntry

/-! A single controlled height is sufficient for the required distance bound at that height. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {m H b : ℕ}

theorem tight_at (hm : 0 < m) (q : PlaneLabelledTree m)
    (hr : Solo (originalPlaneLabelledTreeContour hm q))
    (hs : Flat (originalPlaneSpatialTree q) 0 (-1) (-(H : ℤ)) b)
    (hb : 0 < b) (hd : floorLabel (originalPlaneSpatialTree q) 0 ≤ -(H : ℤ) - b) :
    TightAt (originalPlaneLabelledTreeContour hm q) H (2 * b) := by
  let c := (originalPlaneLabelledTreeContour hm q).contour
  have hsize : c.size = 2 * (originalPlaneSpatialTree q).numNodes := by
    rw [original_size]
    exact originalPlaneSpatialContour_duration q
  obtain ⟨p, h, hf⟩ := flat_envelope (H := H) (b := b) (tracks_contour hm q)
    hsize hr (by simpa using hs) (by omega) (by simpa using hd)
  intro γ η hγ hη hγ' hη'
  obtain ⟨i, hi, h₁, h₂⟩ := h.visits γ hγ le_rfl hγ'
  obtain ⟨j, hj, h₃, h₄⟩ := h.visits η hη le_rfl hη'
  have hd' (a d : ℕ) (had : a ≤ d) (hd : d ≤ p H)
      (ha : c.label (c.corner a) = c.label (c.corner 0) - H)
      (he : c.label (c.corner d) = c.label (c.corner 0) - H) :
      c.successorGraph.dist (some (c.corner a)) (some (c.corner d)) ≤ 2 * b := by
    let u := c.label (c.corner 0) - H - b + 1
    have hh := c.successorGraph_dist_le_arc a d had (max c.minimum u) (le_max_left _ _) (by
      intro k _ hk
      exact max_le (c.minimum_le _) (hf k (hk.trans hd)))
    unfold u at hh
    omega
  rw [h₁, h₃]
  rcases le_total i j with h' | h'
  · exact hd' i j h' hj h₂ h₄
  rw [SimpleGraph.dist_comm]
  exact hd' j i h' hi h₄ h₂

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
