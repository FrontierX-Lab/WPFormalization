import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopReverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldExtend

/-! A band of low labels with a distinguished side at the two cuts. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type}

def Band (c : CyclicLabelledContour V) (low high : ℤ) (x : Option V) : Prop :=
  low ≤ c.pointedLabel x ∧ c.pointedLabel x ≤ high

def Side (c : CyclicLabelledContour V) (E : ℕ) (low : ℤ)
    (right : Bool) (x : Option V) : Prop :=
  ∃ k ≤ E, some (c.corner k) = x ∧
    if right then ∀ j, k ≤ j → j ≤ E → low ≤ c.label (c.corner j)
    else ∀ j ≤ k, low ≤ c.label (c.corner j)

def Blocked (c : CyclicLabelledContour V) (E : ℕ) (low high : ℤ) (M : ℕ) : Prop :=
  ∀ N ≤ M, ∀ s t, CrossingBetweenCuts c E N low high s t → False

def Segment (c : CyclicLabelledContour V) (E : ℕ) (low high : ℤ) (N : ℕ)
    (x y : Option V) : Prop :=
  ∀ i ≤ E, ∀ j ≤ E, some (c.corner i) = x → some (c.corner j) = y →
    ∃ s t, s 0 = i ∧ t N = j ∧ LowCrossing c E i j N low high s t

variable {c : CyclicLabelledContour V} {E N M : ℕ} {low high : ℤ} {x y : Option V}

theorem Segment.zero (h : Band c low high x) : Segment c E low high 0 x x := by
  intro i hi j hj h₁ h₂
  rw [← h₁] at h
  exact ⟨fun _ => i, fun _ => j, rfl, rfl, le_rfl, le_rfl,
    fun _ _ => ⟨hi, hj, Option.some.inj (h₁.trans h₂.symm), h⟩, fun _ hj => by omega⟩

theorem Segment.conflict (h : Segment c E low high N x y) (hl : Side c E low false x)
    (hr : Side c E low true y) (hn : N ≤ M) (hb : Blocked c E low high M) : False := by
  obtain ⟨i, hi, he, hi'⟩ := hl
  obtain ⟨j, hj, hf, hj'⟩ := hr
  obtain ⟨s, t, hs, ht, hc⟩ := h i hi j hj he hf
  apply hb N hn s t
  rw [CrossingBetweenCuts, hs, ht]
  exact ⟨hc, hi', hj'⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
