import Papers.WP.Proof.AlgebraicGeometry.ActualBranchValuationProlongation

/-! Finite Galois normalization over the valuation ring at a geometric component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable (A F L : Type) [CommRing A] [IsDomain A] [ValuationRing A] [Algebra ℂ A]
    [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra F L] [Algebra A L]
    [IsScalarTower A F L]

variable {K : Type} [Field K] [IsAlgClosed K]

theorem galois_component [FiniteDimensional F L] [IsGalois F L]
    (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : A), IsUnit u ∧ algebraMap A F u * ι c = b) :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨W, _, hA⟩ := prolongation A F L
  apply galois_valuation_finite W hA
  intro n hn b
  obtain ⟨c, u, hu, rfl⟩ := hs b
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  let f : A →+* W := (algebraMap A L).codRestrict W (fun a => by
    rw [IsScalarTower.algebraMap_apply A F L]
    exact (hA _).mpr ⟨a, rfl⟩)
  have he : W.valuation (algebraMap A L u) = 1 :=
    (W.valuation_eq_one_iff (f u)).mp (hu.map f)
  refine ⟨ι z, ?_⟩
  rw [← map_pow, ← map_pow, ← map_pow, hz, map_mul,
    ← IsScalarTower.algebraMap_apply A F L, map_mul, he, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
