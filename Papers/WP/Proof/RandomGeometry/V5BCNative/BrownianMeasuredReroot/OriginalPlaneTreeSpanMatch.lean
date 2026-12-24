import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanWitness

/-! A cut traversal at arbitrary entrance and exit heights pays for the reference crossing. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}
variable {H Q B M N : ℕ} {a d : Fin n}

theorem offset_height (hi : AtHeight c i H) (hj : AtHeight c j M) (hm : M ≤ H) :
    offset c i (vertex c j) = (H : ℤ) - M := by
  have h₁ := hi.2
  have h₂ := hj.2
  rw [offset_vertex, abs_of_nonpos (by omega)]
  omega

theorem ReverseGrowth.match_cost (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (h : 0 < Q) (hq : Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ))
    (hj : AtHeight c j Q) (ha : AtHeight c a M) (ht : c.target d = some k)
    (hk : k < d) (hz : z c d ≤ z c (start c)) (hk' : AtHeight c k N)
    (hm : M ≤ H) (hn : N ≤ H)
    (hp : plain c p) (hr : Route c p (vertex c a) (vertex c d)) :
    ∃ L : ℕ, Through c j L ∧ L + M + N ≤ p.length + 1 + 2 * Q + B := by
  obtain ⟨i, hi⟩ := first_at_height h₀ (h.trans_le hq) (by omega)
  let S := H - M + p.length + 1 + (H - N)
  have hs : Span c i S := by
    refine ⟨a, d, k, p, ha.1, ht, hk, hz, hp, hr, ?_⟩
    rw [offset_height hi ha hm, offset_height hi hk' hn]
    unfold S
    omega
  obtain ⟨L, hL, he⟩ := hg.through h₀ h hq hh hi hj hs
  unfold S at he
  exact ⟨L, hL, by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
