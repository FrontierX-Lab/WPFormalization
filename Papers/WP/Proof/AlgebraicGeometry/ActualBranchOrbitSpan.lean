import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDiagonalExpansion

/-! Descent of the integral diagonal expansion using the orbit sum. -/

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

variable {A : Type} [CommRing A] [Algebra A F] [Algebra A L] [IsScalarTower A F L]

def boundedAlgebra (hA : ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F)) :
    Subalgebra A L where
  __ := (D).toSubsemiring
  algebraMap_mem' a σ := by
    rw [IsScalarTower.algebraMap_apply A F L, σ.commutes]
    exact (hA _).mpr ⟨a, rfl⟩

variable [FiniteDimensional F L] [IsGalois F L]

theorem bounded_trace (hA : ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F))
    {x : L} (hx : x ∈ D) : ∃ a : A, algebraMap A L a = ∑ τ : G, τ x := by
  have he : (∑ τ : G, τ x) ∈ (⊥ : IntermediateField F L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : G => τ x)
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp he
  have h : algebraMap F L b ∈ W := by
    rw [hb]
    exact W.toSubring.sum_mem (fun τ _ => hx τ)
  obtain ⟨a, ha⟩ := (hA _).mp h
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply A F L, ha, hb]⟩

variable [CharZero (IsLocalRing.ResidueField W)]

theorem bounded_fg (hA : ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F))
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b)) :
    (boundedAlgebra W hA).toSubmodule.FG := by
  classical
  obtain ⟨I, _, u, v, he⟩ := diagonal_expansion W hv
  let M := Submodule.span A (Set.range (fun i => (u i).val))
  refine Submodule.fg_def.mpr ⟨_, Set.finite_range (fun i => (u i).val), le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (u i).property
  intro x hx
  change x ∈ D at hx
  have hsum : (∑ i, (u i).val * ∑ τ : G, τ ((v i).val * x)) ∈ M := by
    apply M.sum_mem
    intro i _
    obtain ⟨a, ha⟩ := bounded_trace W hA ((D).mul_mem (v i).property hx)
    rw [← ha, mul_comm, ← Algebra.smul_def]
    exact M.smul_mem a (Submodule.subset_span ⟨i, rfl⟩)
  simp only [Finset.mul_sum, map_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← mul_assoc, ← Finset.sum_mul, he, ite_mul, one_mul, zero_mul] at hsum
  simpa using hsum

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
