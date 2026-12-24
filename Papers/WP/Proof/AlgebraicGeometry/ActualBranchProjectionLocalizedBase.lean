import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionAffineSource

/-! Localizing a finite dominant projection to the normal line preserves going down. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

variable {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A]
    [IsDomain A] [Algebra P A] [Module.Finite P A]

theorem localized_projection (hi : Function.Injective (algebraMap P A))
    (s : P) (hs : s ≠ 0) (S D : Type) [CommRing S] [CommRing D]
    [Algebra P S] [IsLocalization.Away s S]
    [Algebra P D] [Algebra A D] [IsScalarTower P A D]
    [IsLocalization.Away (algebraMap P A s) D] :
    ∃ _ : Algebra S D, IsScalarTower P S D ∧ Module.Finite S D ∧ Algebra.HasGoingDown S D := by
  let M := Submonoid.powers s
  have : IsLocalization (Algebra.algebraMapSubmonoid A M) D := by
    unfold M
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have : IsLocalization (Submonoid.map (algebraMap P A) M) D :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid A M) D)
  have hm : M ≤ Submonoid.comap (algebraMap P A) (Submonoid.map (algebraMap P A) M) :=
    fun x hx => ⟨x, hx, rfl⟩
  let f : S →+* D := IsLocalization.map D (algebraMap P A) hm
  let _ := f.toAlgebra
  have h : IsScalarTower P S D := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply P A D]
    exact (IsLocalization.map_eq (S := S) (Q := D) hm a).symm
  have hfin : Module.Finite S D := Module.Finite.of_isLocalization P A M
  have hin : Function.Injective f := IsLocalization.map_injective_of_injective M S D hi
  have : IsDomain S := IsLocalization.Away.isDomain S hs
  have : IsIntegrallyClosed S :=
    isIntegrallyClosed_of_isLocalization S M (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have : IsDomain D := IsLocalization.Away.isDomain D
    ((map_ne_zero_iff (algebraMap P A) hi).mpr hs)
  refine ⟨inferInstance, h, hfin, going_down ?_⟩
  exact fun a ha => mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff f hin).mpr ha)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
