import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontLast

/-! Lift the ordinary part into the original contour, preserving its length and endpoints. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

def Flight (C : CyclicLabelledContour V) (E m : ℕ) (w : Option V)
    (low : ℤ) (right : Bool) (P : ℕ) (s t : ℕ → ℕ) : Prop :=
  (∃ a b, LowCrossing C E (s 0) (t P) P a b s t) ∧
    clockVertex C (s P) = w ∧
    (if right then ∀ i, s 0 ≤ i → i ≤ E → low ≤ C.label (C.corner i)
     else ∀ i ≤ s 0, low ≤ C.label (C.corner i)) ∧
    C.successorGraph.dist (clockVertex C m) (clockVertex C (s 0)) + P ≤
      C.successorGraph.dist (clockVertex C m) w

theorem flight_of_avoids (hm : Landing c.contour 0 mid m)
    (hl : Landing c.contour 0 low l) (hd : low ≤ mid)
    (hn : ¬OnCost c.contour m w (clockVertex c.contour l) B) :
    ∃ right P s t, Flight c.contour n m w low right P s t := by
  obtain ⟨a, b, right, y, P, hs, hp, hv⟩ := escape_of_avoids hm hl hd hn
  obtain ⟨i, hi, he, hs'⟩ := hs
  obtain ⟨j, hj, hj'⟩ : ∃ j ≤ n, some (c.contour.corner j) = w := by
    cases w with
    | none =>
      have hh : OnCost c.contour m none none 0 := by simp [OnCost]
      exact (hn ((hh.mono _).bottom hm hl hd)).elim
    | some v =>
      obtain ⟨j, rfl⟩ := c.visits v
      exact ⟨_, j.isLt.le, by rw [c.contour_corner_fin]⟩
  obtain ⟨s, t, hu, ht, hc⟩ := hp.reverse i hi j hj he hj'
  have hf := (hc.2.2.1 P le_rfl).2.2.1
  rw [ht] at hf
  refine ⟨right, P, s, t, ⟨a, b, ?_⟩, ?_, ?_, ?_⟩
  · rwa [hu, ht]
  · rwa [clockVertex, hf]
  · rwa [hu]
  · change some (c.contour.corner i) = _ at he
    have hh : clockVertex c.contour (s 0) = y := by rw [clockVertex, hu, he]
    rwa [hh]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
