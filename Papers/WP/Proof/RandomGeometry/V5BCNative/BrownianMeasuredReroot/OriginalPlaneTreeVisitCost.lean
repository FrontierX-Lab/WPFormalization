import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitSlice

/-! Any two vertices in a lifted crossing are at distance at most their step difference. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem portion_dist (hp : LowCrossing C E a b P low high s t)
    (hu : u ≤ w) (hw : w ≤ P) :
    C.successorGraph.dist (some (C.corner (s u))) (some (C.corner (s w))) ≤ w - u := by
  let s' (j : ℕ) := s (u + j)
  let t' (j : ℕ) := t (u + j)
  have h : LowCrossing C E (s' 0) (t' (w - u)) (w - u) low high s' t' := by
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro j hj
      exact hp.2.2.1 (u + j) (by omega)
    intro j hj
    exact hp.2.2.2 (u + j) (by omega)
  obtain ⟨p, he⟩ := crossing_walk h _ le_rfl
  have hd := C.successorGraph.dist_le p
  unfold s' at hd
  rwa [he, Nat.add_zero, Nat.add_sub_of_le hu] at hd

theorem through_portion (hp : LowCrossing C E a b P low high s t)
    (hc : C.successorGraph.Connected) (hu : u ≤ w) (hw : w ≤ P)
    (h : C.successorGraph.dist (some (C.corner (s u))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s w))) ≤ w - u + B) :
    C.successorGraph.dist (some (C.corner (s 0))) (some (C.corner l)) +
      C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) +
      C.successorGraph.dist (some (C.corner r)) (some (C.corner (s P))) ≤ P + B := by
  have h₁ := portion_dist hp (Nat.zero_le u) (hu.trans hw)
  have h₂ := portion_dist hp hw le_rfl
  have h₃ := hc.dist_triangle (u := some (C.corner (s 0))) (v := some (C.corner (s u)))
    (w := some (C.corner l))
  have h₄ := hc.dist_triangle (u := some (C.corner r)) (v := some (C.corner (s w)))
    (w := some (C.corner (s P)))
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
