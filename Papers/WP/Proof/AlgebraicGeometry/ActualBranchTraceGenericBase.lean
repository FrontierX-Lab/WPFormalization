import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGenericDedekind
/-! The generic parameter line before and after restricting to a centred basic open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {V A R U : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [CommRing R] [CommRing U] [IsDomain R]
    [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra V R] [Algebra V[X] R] [IsScalarTower V V[X] R]
    [Algebra A R] [IsScalarTower V[X] A R]
    [IsLocalization.AtPrime R (above (residue V))]
    [Algebra A U] [IsLocalization (Algebra.algebraMapSubmonoid A V⁰) U]
    (p : V[X]) [IsLocalization.Away p A] (hp : IsUnit (p.eval 0))

local notation "L" => R ⊗[A] U

include hp in
theorem generic_base :
    IsLocalization (Algebra.algebraMapSubmonoid R V⁰) (L) ∧
    Injective (algebraMap R (L)) ∧ IsDomain (L) ∧
    ∃ M : Submonoid U, 0 ∉ M ∧ IsLocalization M (L) := by
  let N := Algebra.algebraMapSubmonoid A (above (residue V)).primeCompl
  let _ : IsLocalization N R := localize_open _ p (special_locus (residue V) p hp).1
  let _ : IsScalarTower V A R := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply V V[X] A,← IsScalarTower.algebraMap_apply V[X] A R,
      ← IsScalarTower.algebraMap_apply V V[X] R]
  let _ : IsLocalization (Algebra.algebraMapSubmonoid R V⁰) (L) := by
    rw [← Algebra.algebraMapSubmonoid_map_eq V⁰ (IsScalarTower.toAlgHom V A R)]
    exact inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid R (Algebra.algebraMapSubmonoid A V⁰)) (L))
  have hm : Algebra.algebraMapSubmonoid R V⁰ ≤ R⁰ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero, IsScalarTower.algebraMap_apply V V[X] R]
    have hi : Injective (algebraMap V[X] R) :=
      IsLocalization.injective R (above (residue V)).primeCompl_le_nonZeroDivisors
    intro e
    exact nonZeroDivisors.ne_zero hx (C_injective (hi (by rw [map_zero,map_zero]; exact e)))
  let _ := IsLocalization.isDomain_of_le_nonZeroDivisors (L) hm
  refine ⟨inferInstance,IsLocalization.injective _ hm,inferInstance,
    Algebra.algebraMapSubmonoid U N,?_,inferInstance⟩
  intro h
  exact (IsLocalization.map_units (L) (⟨0,h⟩ : Algebra.algebraMapSubmonoid U N)).ne_zero
    (map_zero _)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
