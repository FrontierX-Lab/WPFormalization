import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamReach

/-! Every nonzero winding forces a crossing within the label band of its return radius. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N M : ℕ} {c : FiniteLabelledContour V n} {low high : ℤ}
    {i j : Fin n} {r : ℝ}

theorem label_lipschitz (c : FiniteLabelledContour V n) (x y : Option V) :
    c.contour.pointedLabel x - c.contour.successorGraph.dist x y ≤ c.contour.pointedLabel y ∧
      c.contour.pointedLabel y ≤ c.contour.pointedLabel x +
        c.contour.successorGraph.dist x y := by
  have h₁ := c.repointed_successorGraph_connected.dist_triangle (u := x) (v := y) (w := none)
  have h₂ := c.repointed_successorGraph_connected.dist_triangle (u := y) (v := x) (w := none)
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at h₂
  have hx := pointed_dist c.contour x
  have hy := pointed_dist c.contour y
  omega

theorem Twists.crossing {x : Option V} (ht : Twists c x N)
    (hl : low ≤ c.contour.pointedLabel x - (N / 2 : ℕ))
    (hh : c.contour.pointedLabel x + (N / 2 : ℕ) ≤ high)
    (hm : c.contour.pointedLabel none < low) (h₀ : high < z c (start c))
    (hs : Side c.contour n low false x) (hn : N ≤ M) :
    ¬Blocked c.contour n low high M := by
  intro hb
  have hd (y : Option V) (hy : 2 * c.contour.successorGraph.dist x y ≤ N) :
      Band c.contour low high y := by
    have := label_lipschitz c x y
    unfold Band
    omega
  rcases ht with h | h | ⟨l, hr, hu, he⟩
  · have ha : c.contour.pointedLabel (origin c) = z c (start c) := z_eq c (start c)
    exact h₀.not_ge (ha.ge.trans (hd _ h).2)
  · exact hm.not_ge (hd _ h).1
  have hv := hr.reach h₀.le hm hb (hu.trans hn)
    (fun d h => ⟨hd _ ((hr.dist_head h).trans hu), hd _ ((hr.dist_tail h).trans hu)⟩)
    (hd x (by simp)) hs
  exact he (hv.eq hb (hu.trans hn) hs)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
