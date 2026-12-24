import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontLift
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchIncident

/-! The ordinary part remains geodesic at every intermediate point. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

theorem Flight.controls (hf : Flight C E m w low right P s t)
    (hc : C.successorGraph.Connected) (hi : i ≤ P) :
    OnCost C m w (clockVertex C (s i)) 0 ∧
      C.successorGraph.dist (clockVertex C m) (clockVertex C (s i)) =
        C.successorGraph.dist (clockVertex C m) (clockVertex C (s 0)) + i ∧
      C.successorGraph.dist (clockVertex C (s i)) w ≤ P - i := by
  obtain ⟨⟨_, _, hp⟩, he, _, hd⟩ := hf
  have hl := portion_dist hp (Nat.zero_le i) hi
  have hr := portion_dist hp hi le_rfl
  have h₁ := hc.dist_triangle (u := clockVertex C m) (v := clockVertex C (s 0))
    (w := clockVertex C (s i))
  have h₂ := hc.dist_triangle (u := clockVertex C m) (v := clockVertex C (s i)) (w := w)
  subst w
  unfold OnCost clockVertex at *
  omega

theorem Flight.at_start (hf : Flight C E m w low right P s t) :
    s 0 ≤ E ∧ low ≤ C.label (C.corner (s 0)) := by
  obtain ⟨⟨_, _, hp⟩, _, hs, _⟩ := hf
  have hi := (hp.2.2.1 _ (Nat.zero_le P)).1
  refine ⟨hi, ?_⟩
  split at hs
  · exact hs _ le_rfl hi
  exact hs _ le_rfl

theorem Flight.leave (hf : Flight C E m w low right P s t)
    (hd : C.pointedLabel w < z - 8 * r ∨ top < C.pointedLabel w)
    (hp : ∀ j, a ≤ j → j ≤ b → z - 8 * r ≤ C.label (C.corner j) ∧
      C.label (C.corner j) ≤ top) :
    s P < a ∨ b < s P := by
  by_contra! hs
  have := hp _ hs.1 hs.2
  rw [← hf.2.1, clockVertex, CyclicLabelledContour.pointedLabel] at hd
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
