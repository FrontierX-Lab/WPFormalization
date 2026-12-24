import Papers.WP.Proof.Comparison.V5Foundations.MarkedHarmonic.ExactMarkedHarmonicRatio
import Papers.WP.Proof.Comparison.V5Foundations.MarkedHarmonic.BoundedMassCentralReciprocal
/-! The complete original PF16 statement with the actual closed normalized model. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMarkedHarmonicProof
open WP.Analysis Set
theorem marked_harmonic_normalization_proved :
    (∀ g p : ℕ, Stable g p → ∀ Y ∈ Ico (0:ℝ) y₀,
      a Y^(complexity g p)*r Y^(dimension g p)*markedModel g p Y =
        normalizedMarkedModel g p Y) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      ∀ Y ∈ Icc (0:ℝ) y₀,
        |normalizedMarkedModel g p Y/model g (List.replicate p 0) Y-1| ≤
          C/(complexity g p:ℝ)) := by
  refine ⟨normalizedMarkedModel_scaling,?_⟩
  intro p hp
  obtain ⟨C,hC,H,hH,herror⟩ := harmonic_central_reciprocal_bounded ((p:ℝ)/2) (by positivity)
  refine ⟨C,hC,max 2 H,by omega,?_⟩
  intro g hg Y hY
  have hg2 : 2≤g := by omega
  have hcomplexity : g≤complexity g p := by unfold complexity;omega
  have hh : H≤complexity g p := by omega
  have hd : (dimension g p:ℝ)-3*(complexity g p:ℝ)/2= -(p:ℝ)/2 := by
    unfold dimension complexity
    rw [Nat.cast_sub (by omega : 3≤3*g+p),Nat.cast_sub (by omega : 2≤2*g+p)]
    push_cast
    ring
  rw [normalized_marked_harmonic_ratio_exact g p hg2 hp Y hY]
  exact herror (complexity g p) hh Y hY (dimension g p) (by rw [hd,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg p)];norm_num)

end WP.V5.FoundationsMarkedHarmonicProof
