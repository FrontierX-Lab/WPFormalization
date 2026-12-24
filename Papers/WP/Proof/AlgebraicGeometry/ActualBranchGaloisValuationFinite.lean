import Papers.WP.Proof.AlgebraicGeometry.ActualBranchOrbitSpan

/-! Finiteness of the actual integral closure from a prolonged valuation. -/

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

theorem bounded_of_integral (hA : ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F))
    {x : L} (hx : _root_.IsIntegral A x) : x ∈ D := by
  let f : A →+* W := (algebraMap A L).codRestrict W (fun a => by
    rw [IsScalarTower.algebraMap_apply A F L]
    exact (hA _).mpr ⟨a, rfl⟩)
  let : Algebra A W := f.toAlgebra
  let : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq' rfl
  intro σ
  have he : _root_.IsIntegral A (σ x) := hx.map σ
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (he.tower_top (A := W))
  rw [← hz]
  exact z.property

variable [FiniteDimensional F L] [IsGalois F L] [CharZero (IsLocalRing.ResidueField W)]

theorem galois_valuation_finite
    (hA : ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F))
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      W.valuation (algebraMap F L c) ^ n = W.valuation (algebraMap F L b)) :
    Module.Finite A (integralClosure A L) := by
  have hg := bounded_fg W hA hv
  have he : integralClosure A L = boundedAlgebra W hA := by
    ext x
    exact ⟨fun hx => bounded_of_integral W hA hx, IsIntegral.of_mem_of_fg _ hg x⟩
  rw [he]
  exact Module.Finite.iff_fg.mpr hg

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
