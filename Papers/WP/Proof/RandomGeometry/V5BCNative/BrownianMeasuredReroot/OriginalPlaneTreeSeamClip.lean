import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamBand

/-! Open paths between prescribed corners can be read in either direction. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {c : CyclicLabelledContour V} {E N M : ℕ} {low high : ℤ}
    {x y : Option V}

theorem Segment.reverse (h : Segment c E low high N x y) :
    Segment c E low high N y x := by
  intro i hi j hj he hf
  obtain ⟨s, t, hs, ht, hc⟩ := h j hj i hi hf he
  let u (a : ℕ) := t (N - a)
  let v (a : ℕ) := s (N - a)
  have hu : u 0 = i := by unfold u; rw [Nat.sub_zero, ht]
  have hv : v N = j := by unfold v; rw [Nat.sub_self, hs]
  refine ⟨u, v, hu, hv, hu.le, hv.ge, ?_, ?_⟩
  · intro a _
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.2.2.1 (N - a) (by omega)
    rw [h₃] at h₄
    exact ⟨h₂, h₁, h₃.symm, h₄⟩
  intro a ha
  have hw := hc.2.2.2 (N - (a + 1)) (by omega)
  rw [show N - (a + 1) + 1 = N - a by omega] at hw
  exact hw.symm

theorem Segment.prepend (h : Segment c E low high N x y) {u : Option V}
    (hb : Band c low high u) {k l : ℕ} (hk : k ≤ E) (hl : l ≤ E)
    (hu : some (c.corner k) = u) (hx : some (c.corner l) = x)
    (he : c.IsSuccessorCorner k l ∨ c.IsSuccessorCorner l k) :
    Segment c E low high (N + 1) u y := by
  intro i hi j hj hi' hj'
  obtain ⟨s, t, hs, ht, hc⟩ := h l hl j hj hx hj'
  let a (n : ℕ) : ℕ := Nat.casesOn n i s
  let b (n : ℕ) : ℕ := Nat.casesOn n k t
  refine ⟨a, b, rfl, ht, le_rfl, ht.ge, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero =>
      rw [← hi'] at hb
      exact ⟨hi, hk, Option.some.inj (hi'.trans hu.symm), hb⟩
    | succ n => exact hc.2.2.1 n (by omega)
  intro n hn
  cases n with
  | zero =>
    change c.IsSuccessorCorner k (s 0) ∨ c.IsSuccessorCorner (s 0) k
    rwa [hs]
  | succ n => exact hc.2.2.2 n (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
