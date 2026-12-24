import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontPath

/-! Stop a path from the marked vertex at its first wrapped edge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

def Escape (C : CyclicLabelledContour V) (n : ℕ) (low a b : ℤ) (N : ℕ)
    (x y : Option V) : Prop :=
  ∃ (right : Bool) (u : Option V) (P : ℕ), Side C n low right u ∧
    Segment C n a b P x u ∧ C.successorGraph.dist y u + P ≤ N

theorem Route.escape {p : List (Dart n)} {a b : ℤ} (h : Route c p x y)
    (h₀ : low ≤ z c (start c)) (hs : Side c.contour n low false y)
    (he : ∀ v, c.contour.successorGraph.dist y v + c.contour.successorGraph.dist v w ≤
      c.contour.successorGraph.dist y w → Eligible c low v ∧ Band c.contour a b v)
    (hd : p.length + c.contour.successorGraph.dist x w ≤ c.contour.successorGraph.dist y w) :
    Escape c.contour n low a b p.length x y := by
  induction p generalizing x with
  | nil =>
    rw [Route] at h
    subst x
    exact ⟨false, y, 0, hs, Segment.zero (he _ (by simp)).2, by simp⟩
  | cons d p ih =>
    have h₁ := h.dist_le
    rw [Route] at h
    obtain ⟨rfl, ht⟩ := h
    rw [SimpleGraph.dist_comm] at h₁
    have hv := ht.dist_le
    rw [SimpleGraph.dist_comm] at hv
    have h₂ := c.repointed_successorGraph_connected.dist_triangle
      (u := c.dartVertex (dartFlip d)) (v := c.dartVertex d) (w := w)
    rw [SimpleGraph.dist_comm (u := c.dartVertex (dartFlip d)) (v := c.dartVertex d),
      dart_dist] at h₂
    rw [List.length_cons] at hd
    have hz : p.length + c.contour.successorGraph.dist (c.dartVertex (dartFlip d)) w ≤
        c.contour.successorGraph.dist y w := by omega
    have hx := he (c.dartVertex d) (by rw [List.length_cons] at h₁; omega)
    have hy := he (c.dartVertex (dartFlip d)) (by omega)
    rcases eligible_edge h₀ hx.1 hy.1 with ⟨r, hr⟩ | ho
    · exact ⟨r, _, 0, hr, Segment.zero hx.2, by simpa using h₁⟩
    obtain ⟨r, u, P, hu, hw, hh⟩ := ih ht hz
    obtain ⟨i, hi, j, hj, hx', hy', hxy⟩ := ho
    exact ⟨r, u, P + 1, hu, hw.prepend hx.2 hi hj hx' hy' hxy,
      by rw [List.length_cons]; omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
