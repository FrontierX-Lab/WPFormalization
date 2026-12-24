import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoReverse

/-! The same two-height estimate applies to any prescribed pair in the admissible range. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {K R G H Q : ℕ} {D : ℤ}

theorem reverse_pair_mass (hK : 10 ^ 100 ≤ K) (hR : 2 ≤ R) (hG : 0 < G)
    (hD : 3 * band K R ≤ D) (hA : D ≤ 5000 * band K R)
    (hh : H ≤ band K R) (hu : 2 * H ≤ G * (R / 2)) (hq : K * R ≤ Q) (hq' : Q ≤ H)
    (hT : margin ((G + 2) * groupSize K) + 2 ≤ K * R) :
    let n := (G + 2) * groupSize K
    ∃ F : Finset Forest, (∀ v ∈ F, ReverseTree H Q (8 * (margin n + 1)) D v) ∧
      payment n / (band K R : ℝ) ^ 2 ≤ ∑ v ∈ F, treeWeight v := by
  let ps := wallPattern K R (G + 2)
  have hp : ps.length = (G + 2) * groupSize K := wallPattern_length _ _ _
  have h₀ : (K : ℤ) * R ≤ band K R := by unfold band; rw [mul_assoc]; omega
  obtain ⟨F, hf, ha⟩ := swap_pair_mass hK (by omega : 0 < R) (by omega : (K : ℤ) * R ≤ D)
    hA ps (wallPattern_legal _ _ _) (by omega) hq' (by rwa [hp]) hq
  rw [hp] at hf ha
  refine ⟨F, ?_, ha⟩
  intro v hv
  obtain ⟨t, hr, ht, h₁, h₂⟩ := hf v hv
  exact reverse_tree hr ht hR hG hD hh hu hq hq' (by omega)
    (by omega) (by push_cast; exact h₁) (by push_cast; exact h₂)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
