import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePrimitiveChart

/-! Primitive representatives in a localization at a point of the affine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra V R] [Algebra R S]
    [Algebra V[X] R] [IsScalarTower V V[X] R] (M : Submonoid V[X]) [IsLocalization M R]
    (hz : ∀ p : V[X], algebraMap R S (algebraMap V[X] R p) = 0 ↔
      p ∈ Ideal.map C (maximalIdeal V))

variable {B : Type} [CommRing B] [Algebra R B] [Module.Finite R B] [Free R B]
    [IsDomain R] [IsDomain S] [CharZero S] [IsReduced (S ⊗[R] B)]
    (hs : Surjective (algebraMap R S))

include hz M hs in
theorem chart_clears {L : Type} [CommRing L] [Algebra R L]
    [IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L]
    (hi : Injective (algebraMap R L)) {q : B}
    (h : Clears L ((1 : L) ⊗ₜ[R] q)) : Clears S ((1 : S) ⊗ₜ[R] q) := by
  have hu (d : V) (hd : algebraMap R S (algebraMap V R d) ≠ 0) : IsUnit d := by
    apply notMem_maximalIdeal.mp
    intro hm
    apply hd
    rw [IsScalarTower.algebraMap_apply V V[X] R]
    exact (hz _).mpr (Ideal.mem_map_of_mem C hm)
  have hM : M ≤ V[X]⁰ := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    rintro rfl
    have he := IsLocalization.map_units R (⟨0,hx⟩ : M)
    exact he.ne_zero (map_zero _)
  have hinj : Injective (algebraMap V[X] R) :=
    IsLocalization.injective R hM
  have hv : Injective (algebraMap V R) := by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply V V[X] R,
      IsScalarTower.algebraMap_apply V V[X] R b] at hab
    exact C_injective (hinj hab)
  exact reduce_clears (chart_factor M hz) hs hu hv hi h

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
