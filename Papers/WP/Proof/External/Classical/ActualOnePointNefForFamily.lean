import Papers.WP.Proof.External.Classical.ActualLowSeamComparison
import Papers.WP.Proof.External.Classical.ActualOnePointNefFromIntegralPencilCuts

/-! Use one intersection realization for the entire one-point family.
No variation of the underlying class family is required when the numerical
theory parameter or the genus changes. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

/-- All stable one-point tests on the same class family supply the original
existence conclusion for every numerical theory. Each individual test is
on positive integral combinations of its own psi and logarithmic classes. -/
theorem simultaneous_onePointNef_of_integral_cuts (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1)))
    (hdvv : GeometricPartitionDVV D)
    (cuts : ∀ g, 2 ≤ g → IntegralPencilCuts ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ I : IntersectionRealization.{0} P, I.classes = D ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g, N.realization = I := by
  obtain ⟨I, hI⟩ := realization_of_area_partitions D h hr hf hdvv P
  refine ⟨I, hI, ?_⟩
  intro g hg
  let B := I.classes g 1
  have hk : IntegralPencilCuts ℂ B.integral (B.psi 0) B.kappa₁ (dimension g 1) := by
    unfold B
    rw [hI]
    exact cuts g hg
  refine ⟨⟨I, integralPencilNefCalculus B (B.psi 0) B.kappa₁ hk, ?_, ?_⟩, rfl⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [B]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [B]⟩

end WP.External.TopPairing
