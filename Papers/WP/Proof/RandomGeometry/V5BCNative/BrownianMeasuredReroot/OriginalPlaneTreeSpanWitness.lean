import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanHeight

/-! A traversal at the higher level pays for a traversal through the lower level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}
variable {H Q B N : ℕ}

def Through (c : FiniteLabelledContour V n) (j : Fin n) (N : ℕ) : Prop :=
  2 * (z c j - c.contour.pointedLabel none) ≤ N ∨ Span c j N

theorem Twists.through (ht : Twists c (vertex c j) N) (hf : first c j)
    (hd : 2 * z c j ≤ z c (start c) + c.contour.pointedLabel none) :
    Through c j N := by
  rcases le_or_gt (2 * (z c j - c.contour.pointedLabel none)) (N : ℤ) with hh | hh
  · exact Or.inl hh
  exact Or.inr (ht.span hf (by omega) hh)

theorem ReverseGrowth.through (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (h : 0 < Q) (hq : Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ))
    (hi : AtHeight c i H) (hj : AtHeight c j Q) (hs : Span c i N) :
    ∃ M : ℕ, Through c j M ∧ M + 2 * (H - Q) ≤ N + B := by
  have hd : 2 * z c j ≤ z c (start c) + c.contour.pointedLabel none := by
    have hj' := hj.2
    rw [CyclicLabelledContour.pointedLabel] at hj' ⊢
    omega
  obtain ⟨M, hm, hM⟩ := hg.records h₀ h hq (by omega) hi hj N (hs.twists hi.1)
  exact ⟨M, hm.through hj.1 hd, hM⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
