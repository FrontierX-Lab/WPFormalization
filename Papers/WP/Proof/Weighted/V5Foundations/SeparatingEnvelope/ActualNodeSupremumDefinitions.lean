import Papers.WP.Proof.Weighted.TwoColorLabels
/-! Exact existing finite valid-node supremum, moved to a pure owner. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set
def separatingNodeWeightSup (c : ℝ) (g pivot : ℕ) (d : List ℕ) (g₁ : ℕ)
    (I : Finset ℕ) : ℝ := by
  classical
  let e₁ := selectedNat d I
  let e₂ := selectedNat d ((Finset.range d.length) \ I)
  let B₁ := dimension g₁ (e₁.length+1)
  let B₂ := dimension (g-g₁) (e₂.length+1)
  let S := ((Finset.range (B₁+1)).product (Finset.range (B₂+1))).filter
    (fun uv => uv.1+e₁.sum ≤ B₁ ∧ uv.2+e₂.sum ≤ B₂)
  exact sSup ((fun uv : ℕ × ℕ =>
    clippedWeight c (uv.1::e₁)*clippedWeight c (uv.2::e₂)/clippedWeight c (pivot::d)) '' (S:Set (ℕ × ℕ)))

end WP.V5.Task2.Foundations
