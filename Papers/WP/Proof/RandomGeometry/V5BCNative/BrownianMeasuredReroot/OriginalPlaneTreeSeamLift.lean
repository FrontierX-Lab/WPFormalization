import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldAscent

/-! Localizing a crossing to an interval protected at the maximum height of its path. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {c : CyclicLabelledContour V} {E N M a b u v : ℕ}
    {low high cap : ℤ} {s t : ℕ → ℕ}

theorem protected_strip (hc : LowCrossing c E u v N low cap s t)
    (hl : Anchor c 0 E cap a) (hr : Anchor c 0 E cap (b + 1))
    {j : ℕ} (hj : j ≤ N) : (a ≤ s j ↔ a ≤ t j) ∧ (s j ≤ b ↔ t j ≤ b) := by
  obtain ⟨hs, ht, he, _, hh⟩ := hc.2.2.1 j hj
  have h₁ := hl _ _ (Nat.zero_le _) hs (Nat.zero_le _) ht he hh
  have h₂ := hr _ _ (Nat.zero_le _) hs (Nat.zero_le _) ht he hh
  omega

theorem protected_interval (hc : LowCrossing c E u v N low cap s t)
    (hl : Anchor c 0 E cap a) (hr : Anchor c 0 E cap (b + 1))
    (hh : cap ≤ high) (hn : N ≤ M) (hb : Shield c E a b u v low high M)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (hi : s i ≤ u)
    (h : ∀ k, i ≤ k → k ≤ j → a ≤ s k ∧ s k ≤ b) : t j < v := by
  by_contra! hv
  let f (k : ℕ) := i + k
  have hf (k : ℕ) (hk : k ≤ j - i) : i ≤ f k ∧ f k ≤ j := by unfold f; omega
  apply hb (j - i) (by omega) (s ∘ f) (t ∘ f)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := hf k hk
    obtain ⟨h₃, h₄⟩ := h _ h₁ h₂
    have hp := protected_strip hc hl hr (h₂.trans hj)
    exact ⟨h₃, h₄, hp.1.mp h₃, hp.2.mp h₄⟩
  refine ⟨hi, by rw [Function.comp_apply]; unfold f; rwa [Nat.add_sub_of_le hij], ?_, ?_⟩
  · intro k hk
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc.2.2.1 _ ((hf k hk).2.trans hj)
    exact ⟨h₁, h₂, h₃, h₄, h₅.trans hh⟩
  intro k hk
  exact hc.2.2.2 (f k) (by unfold f; omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
