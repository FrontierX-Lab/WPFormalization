import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSlice

/-! Transfer the absence of crossings in a side branch to the full contour
for paths restricted to a prescribed interval of corners. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V U : Type}

def InStrip (a b N : ℕ) (s t : ℕ → ℕ) : Prop :=
  ∀ j ≤ N, a ≤ s j ∧ s j ≤ b ∧ a ≤ t j ∧ t j ≤ b

def Shield (c : CyclicLabelledContour V) (E a b l r : ℕ) (low high : ℤ) (R : ℕ) : Prop :=
  ∀ N ≤ R, ∀ s t, InStrip a b N s t → LowCrossing c E l r N low high s t → False

variable {c : CyclicLabelledContour V} {d : CyclicLabelledContour U}
  {A B E a b R : ℕ} {shift low high : ℤ}

theorem WallSlot.shield (h : WallSlot c d A B E shift low) (hb : 0 < B)
    (hslot : ∀ u v : ℕ, a ≤ u → u ≤ b → a ≤ v → v ≤ b →
      c.corner u = c.corner v → c.label (c.corner u) ≤ high →
      (u ≤ A ↔ v ≤ A) ∧ (A + B ≤ u ↔ A + B ≤ v))
    (hno : ∀ D ≤ R, ∀ u v, CrossingBetweenCuts d B D (low - shift) (high - shift) u v → False) :
    Shield c E a b A (A + B) low high R := by
  intro N hN s t hstrip hc
  have hpr : ProtectedSlot A B N s t := by
    intro j hj
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hstrip j hj
    obtain ⟨_, _, h₅, _, h₆⟩ := hc.2.2.1 j hj
    exact hslot _ _ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨D, u, v, hD, hd⟩ := h.slice hc hpr le_rfl le_rfl hb
  exact hno D (by omega) u v hd

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
