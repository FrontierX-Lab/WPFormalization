import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.SeriesIdentification
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralParentTransfer

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedCoefficient
open Set WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

/-- T.4 at the computed actual parent saddle for the literal same-G classified
WP coefficient numerator. No arbitrary allocation/numerator object is input. -/
theorem classified_parent_coefficient_transfer (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b w : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      2*d+(b+w)+16 ≤ g → a₀ ≤ n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (classifiedGraphSeries P G b w (g-d) q p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ≤
            C * x^((a₀ : ℤ)-1) * (classifiedGraphValue P G b w (g-d) q p Lc Ls x / markedF P g 1 x) := by
  obtain ⟨C,M,hC,hM,hbound⟩ := literal_parent_boundary_transfer P G (b+w)
    (joinedDegrees q p) (joinedDegrees_positive q p hq hp) L₀ hL₀
  refine ⟨C,M,hC,hM,?_⟩
  intro g d a₀ n Lc Ls hLc hLs hg ha₀ hsize
  have h := hbound g d a₀ n (joinedLengths q p Lc Ls) (joinedAllocations b w (g-d) p)
    (joinedLengths_box q p Lc Ls L₀ hLc hLs)
      (fun a ha => joinedAllocations_genus_sum b w (g-d) p a ha) hg ha₀ hsize
  dsimp only at h
  rw [joined_series_identification,joined_value_identification] at h
  exact h

end WP.V5.Stage1.ClassifiedCoefficient
