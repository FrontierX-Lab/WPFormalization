import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamClip

/-! A prescribed side determines the signed winding of the remaining route. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type}

def Reach (c : CyclicLabelledContour V) (E : ℕ) (low high : ℤ) (N : ℕ)
    (x : Option V) (r : ℝ) : Prop :=
  ∃ (b : Bool) (y : Option V) (m : ℕ), m ≤ N ∧ Side c E low b y ∧
    Segment c E low high m x y ∧ r = if b then 1 else 0

variable {c : CyclicLabelledContour V} {E N M : ℕ} {low high : ℤ} {x y : Option V}
    {r : ℝ} {b : Bool}

theorem Reach.side (h : Side c E low b x) (hb : Band c low high x) :
    Reach c E low high N x (if b then 1 else 0) :=
  ⟨b, x, 0, Nat.zero_le _, h, Segment.zero hb, rfl⟩

theorem Reach.eq (h : Reach c E low high N x r) (hb : Blocked c E low high M)
    (hn : N ≤ M) (hs : Side c E low b x) : r = if b then 1 else 0 := by
  obtain ⟨d, y, m, hm, hy, hc, hr⟩ := h
  cases b <;> cases d
  · exact hr
  · exact (hc.conflict hs hy (hm.trans hn) hb).elim
  · exact (hc.reverse.conflict hy hs (hm.trans hn) hb).elim
  · exact hr

theorem Reach.prepend (h : Reach c E low high N x r) (hb : Band c low high y)
    {k l : ℕ} (hk : k ≤ E) (hl : l ≤ E)
    (hy : some (c.corner k) = y) (hx : some (c.corner l) = x)
    (he : c.IsSuccessorCorner k l ∨ c.IsSuccessorCorner l k) :
    Reach c E low high (N + 1) y r := by
  obtain ⟨d, v, m, hm, hv, hc, hr⟩ := h
  exact ⟨d, v, m + 1, Nat.succ_le_succ hm, hv, hc.prepend hb hk hl hy hx he, hr⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
