import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontStrip

/-! Failure of the lower drop leaves an ordinary path from one boundary to the mark. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

theorem Landing.side (hm : Landing c.contour 0 mid m) (hd : low ≤ mid) :
    Side c.contour n low false (clockVertex c.contour m) := by
  refine ⟨m, hm.lt_period.le, rfl, ?_⟩
  change ∀ j ≤ m, low ≤ c.contour.label (c.contour.corner j)
  intro j hj
  rcases hj.eq_or_lt with rfl | he
  · rwa [hm.2.1]
  exact hd.trans (hm.2.2 j (Nat.zero_le _) he).le

theorem escape_of_avoids (hm : Landing c.contour 0 mid m)
    (hl : Landing c.contour 0 low l) (hd : low ≤ mid)
    (hn : ¬OnCost c.contour m w (clockVertex c.contour l) B) :
    ∃ a b, Escape c.contour n low a b
      (c.contour.successorGraph.dist (clockVertex c.contour m) w) w
      (clockVertex c.contour m) := by
  let f := clockVertex c.contour m
  let D := c.contour.successorGraph.dist f w
  obtain ⟨p, hp, hl'⟩ := shortest_route c w f
  rw [SimpleGraph.dist_comm] at hl'
  have hi : c.contour.pointedLabel f = mid := hm.2.1
  have he (v : Option V) (hv : c.contour.successorGraph.dist f v +
      c.contour.successorGraph.dist v w ≤ D) :
      Eligible c low v ∧ Band c.contour (mid - D) (mid + D) v := by
    have h₀ : OnCost c.contour m w v 0 := hv
    refine ⟨OnCost.eligible hm hl hd hn h₀, ?_⟩
    have ht := label_lipschitz c f v
    unfold Band
    omega
  have h₀ : low ≤ z c (start c) := by
    have hr : low ≤ c.contour.label (c.contour.corner 0) := by
      rcases (Nat.zero_le m).eq_or_lt with hx | hx
      · rw [hx, hm.2.1]
        exact hd
      exact hd.trans (hm.2.2 0 le_rfl hx).le
    exact hr.trans_eq (z_eq c (start c))
  have hs := hp.escape h₀ (hm.side hd) he (by rw [hl', SimpleGraph.dist_self, Nat.add_zero])
  rw [hl'] at hs
  exact ⟨_, _, hs⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
