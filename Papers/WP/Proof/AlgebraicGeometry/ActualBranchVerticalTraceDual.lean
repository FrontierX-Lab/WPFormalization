import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralCoordinates

/-! Dual trace frames at a closed-fibre generic valuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

variable {C : Type} [CommRing C] [IsDomain C] [ValuationRing C] [Algebra ℂ C]
    [Algebra C F] [IsFractionRing C F] [Algebra C L] [IsScalarTower C F L]
    {K : Type} [Field K] [IsAlgClosed K]

theorem vertical_trace_dual (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : C), IsUnit u ∧ algebraMap C F u * ι c = b) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → L),
      (∀ i, _root_.IsIntegral C (u i)) ∧ (∀ i, _root_.IsIntegral C (v i)) ∧
      ∀ x : L, x = ∑ i, u i * algebraMap F L (Algebra.trace F L (v i * x)) := by
  classical
  obtain ⟨W, _, hC⟩ := prolongation C F L
  have hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b) := by
    intro n hn b
    obtain ⟨c, u, hu, rfl⟩ := hs b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hn
    let f : C →+* W := (algebraMap C L).codRestrict W (fun a => by
      rw [IsScalarTower.algebraMap_apply C F L]
      exact (hC _).mpr ⟨a, rfl⟩)
    have he : W.valuation (algebraMap C L u) = 1 :=
      (W.valuation_eq_one_iff (f u)).mp (hu.map f)
    refine ⟨ι z, ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, hz, map_mul,
      ← IsScalarTower.algebraMap_apply C F L, map_mul, he, one_mul]
  obtain ⟨I, _, u, v, he⟩ := diagonal_expansion W hv
  have hi := IsIntegral.of_mem_of_fg _ (bounded_fg W hC hv)
  refine ⟨I, inferInstance, fun i => (u i).val, fun i => (v i).val,
    fun i => hi _ (u i).property, fun i => hi _ (v i).property, ?_⟩
  intro x
  simp only [trace_eq_sum_automorphisms, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, he, ite_mul, one_mul, zero_mul]
  simp

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
