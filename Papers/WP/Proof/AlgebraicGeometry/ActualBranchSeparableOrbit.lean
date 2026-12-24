import Papers.WP.Proof.AlgebraicGeometry.ActualBranchBoundedConjugates

/-! In the extended valuation one element separates every pair of conjugates modulo units. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L : Type} [Field F] [Field L] [Algebra F L]

local notation "G" => L ≃ₐ[F] L

variable (W : ValuationSubring L)

local notation "D" => boundedRing F W


variable [FiniteDimensional F L] [CharZero (IsLocalRing.ResidueField W)]

theorem distinct_reductions
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b)) :
    Function.Injective (residue_action (F := F) W) := by
  intro σ τ he
  have hu : σ * τ⁻¹ = 1 := by
    apply trivial_inertia W.valuation (natural_unit W) hv
    intro y hy
    have hb : y ∈ D := fun ρ => (W.valuation_le_one_iff _).mp (hy ρ)
    let x : D := ⟨τ⁻¹ y, bounded_action W hb τ⁻¹⟩
    have h := (same_residue W σ τ x).mp (DFunLike.congr_fun he x)
    change W.valuation (σ (τ⁻¹ y) - τ (τ⁻¹ y)) < 1 at h
    rw [← AlgEquiv.mul_apply τ, mul_inv_cancel, AlgEquiv.one_apply] at h
    exact h
  exact mul_inv_eq_one.mp hu

theorem separable_orbit
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b)) :
    ∃ b : L, b ∈ D ∧ ∀ σ τ : G, σ ≠ τ → W.valuation (σ b - τ b) = 1 := by
  obtain ⟨x, hx⟩ := separating_element _ (distinct_reductions W hv)
  refine ⟨x.val, x.property, fun σ τ hne => ?_⟩
  have hlt := mt (same_residue W σ τ x).mpr (mt (@hx σ τ) hne)
  exact le_antisymm (W.valuation.map_sub_le
    ((W.valuation_le_one_iff _).mpr (x.property σ))
    ((W.valuation_le_one_iff _).mpr (x.property τ))) (le_of_not_gt hlt)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
