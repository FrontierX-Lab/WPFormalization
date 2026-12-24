import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopShift

/-! A lower bound on the cost at two positions transfers with four times the displacement. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {U V : Type} {l n m : ℕ} {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {c : FiniteLabelledContour V n} {C : c.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} {r : List (Dart l)} {x y : Option U}

def Growth (c : FiniteLabelledContour V n) (u v : Option V) (D B : ℕ) : Prop :=
  ∀ N : ℕ, Twists c u N → ∃ M : ℕ, Twists c v M ∧ M + D ≤ N + B

theorem Growth.transfer (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c)
    (hl : l = 2 * m) (hu : Nat.card U = m + 1)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    {u v : Option V} {D B b : ℕ} (hg : Growth c u v D B)
    (hx : c.contour.successorGraph.dist (φ x) u ≤ b)
    (hy : c.contour.successorGraph.dist (φ y) v ≤ b) :
    Growth a x y D (B + 4 * b) := by
  intro N ht
  have h' := ht.swap h h₀ h₁ hl hu hn hv
  rw [SimpleGraph.dist_comm] at hx
  obtain ⟨M, hm, hD⟩ := hg (N + 2 * b) (h'.shift (by omega))
  have hv' : Twists c (φ y) (M + 2 * b) := hm.shift (by omega)
  have hy' := hv'.swap h.symm (by rw [← h₁, Equiv.symm_apply_apply])
    (by rw [← h₀, Equiv.symm_apply_apply]) hn hv hl hu
  rw [Equiv.symm_apply_apply] at hy'
  exact ⟨M + 2 * b, hy', by omega⟩

theorem Growth.cost {v : Option U} {D B T : ℕ} {p q s : List (Dart l)}
    {u w : Option U} (hg : Growth a x v D B)
    (hp : Route a p x u) (hq : Route a q x w) (hs : Route a s u w)
    (he : score a s ≠ score a q - score a p)
    (ht : ∀ N, Twists a v N → T ≤ N) :
    T + D ≤ p.length + q.length + s.length + B := by
  obtain ⟨M, hm, hD⟩ := hg _ (Twists.between hp hq hs he le_rfl)
  have := ht M hm
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
