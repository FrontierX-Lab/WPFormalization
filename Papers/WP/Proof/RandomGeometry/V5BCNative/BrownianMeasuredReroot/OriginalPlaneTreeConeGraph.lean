import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeVisit

/-! Uniform control of any two descending paths started at the same root. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {H : ℕ} {b : ℤ} {p : ℕ → ℕ}

theorem Envelope.diameter (h : Envelope c H b p) {n : ℕ} (hn : n ≤ H)
    (γ η : ℕ → Option V) (hγ : γ 0 = some (c.corner 0)) (hη : η 0 = some (c.corner 0))
    (hd : ∀ i < n, c.Down (γ i) (γ (i + 1))) (he : ∀ i < n, c.Down (η i) (η (i + 1))) :
    (c.successorGraph.dist (γ n) (η n) : ℤ) ≤ 2 * b := by
  obtain ⟨i, hi, h₁, h₂⟩ := h.visits γ hγ hn hd
  obtain ⟨j, hj, h₃, h₄⟩ := h.visits η hη hn he
  have hd' (a d : ℕ) (had : a ≤ d) (hd : d ≤ p n)
      (ha : c.label (c.corner a) = c.label (c.corner 0) - n)
      (he : c.label (c.corner d) = c.label (c.corner 0) - n) :
      (c.successorGraph.dist (some (c.corner a)) (some (c.corner d)) : ℤ) ≤ 2 * b := by
    let z := c.label (c.corner 0) - n - b + 1
    have hh := c.successorGraph_dist_le_arc a d had (max c.minimum z) (le_max_left _ _) (by
      intro u _ hu
      exact max_le (c.minimum_le _) ((h.2 n hn).2.2.1 u (hu.trans hd)))
    unfold z at hh
    omega
  rw [h₁, h₃]
  rcases le_total i j with h' | h'
  · exact hd' i j h' hj h₂ h₄
  · rw [SimpleGraph.dist_comm]
    exact hd' j i h' hi h₄ h₂

theorem Tracks.single {u t : Forest} {i : Fin 3} {x : ℤ} (hu : u = .node i t .nil)
    (ht : Tracks c 0 (Visibility.sites u x)) (hsize : c.size = 2 * u.numNodes) :
    ∀ j < c.size, c.corner 0 = c.corner j → j = 0 := by
  subst u
  rw [hsize]
  exact fun j hj he => ht.single_root hj he

theorem scan_envelope {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
    (hr : ∃ (i : Fin 3) (t : Forest), originalPlaneSpatialTree q = .node i t .nil)
    (hs : smoothScan (originalPlaneSpatialTree q) 0 (-1) (-(H : ℤ)) b)
    (hb : 0 < b) (hd : floorLabel (originalPlaneSpatialTree q) 0 ≤ -(H : ℤ) - b) :
    ∃ p, Envelope (originalPlaneLabelledTreeContour hm q).contour H b p := by
  have ht := tracks_contour hm q
  have hsize : (originalPlaneLabelledTreeContour hm q).contour.size =
      2 * (originalPlaneSpatialTree q).numNodes := by
    rw [original_size]
    exact originalPlaneSpatialContour_duration q
  obtain ⟨i, t, hu⟩ := hr
  refine ht.envelope hsize (ht.single hu hsize) ?_ hb ?_
  · simpa using hs
  · simpa using hd

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
