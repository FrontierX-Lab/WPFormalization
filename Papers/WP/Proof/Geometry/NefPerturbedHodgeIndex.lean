import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.Geometry.NefAlgebraicIntersectionLimit

/-! Weighted Hodge index on positive perturbations supplies the nef
calculus on the lifted divisor-class cone. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.NefIntersectionCalculus

open WP.NefFoundations

/-- Use the original linear divisor-class map and the same ample
perturbation to obtain the unfactored intersection inequality. -/
def ofPerturbedHodgeIndex {g n : ℕ} (D : DMClasses g n)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (divisorClass : V →ₗ[ℝ] D.Carrier) (nef : V → Prop) (ample : V)
    (hIndex : ∀ x y, nef x → nef y → ∀ k, 1 ≤ k → k < WP.dimension g n →
      ∀ t : ℝ, 0 < t →
        sigPos (weightedIntersectionBilin divisorClass D.integral
          (divisorClass (x + t • ample) ^ (WP.dimension g n - (k + 1)) *
            divisorClass (y + t • ample) ^ (k - 1))).toQuadraticMap ≤ 1)
    (hPositive : ∀ x y, nef x → nef y → ∀ k, 1 ≤ k → k < WP.dimension g n →
      ∀ t : ℝ, 0 < t →
        0 ≤ D.integral
          (divisorClass (x + t • ample) ^ (WP.dimension g n - (k - 1)) *
            divisorClass (y + t • ample) ^ (k - 1))) :
    NefIntersectionCalculus D where
  Nef a := ∃ x, nef x ∧ divisorClass x = a
  teissier a b ha hb k hk hkD := by
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact mixed_power_logconcavity_of_algebraic_positive_perturbations
      divisorClass D.integral x y ample (WP.dimension g n) k hk hkD
      (hIndex x y hx hy k hk hkD) (hPositive x y hx hy k hk hkD)

end WP.External.NefIntersectionCalculus
