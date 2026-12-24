import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGeneric
/-! Trace lattices over valuation charts are saturated for vertical denominators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V R S : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing R] [IsDomain R] [CommRing S] [Algebra V R] [Algebra R S]
    (hf : ∀ r : R, ∃ (d : V) (u : R), algebraMap R S u ≠ 0 ∧ algebraMap V R d * u = r)

variable {B : Type} [CommRing B] [Algebra R B] [Module.Finite R B] [Free R B]
    (hs : Surjective (algebraMap R S))
    [IsDomain S] [CharZero S] [IsReduced (S ⊗[R] B)]
    (hu : ∀ d : V, algebraMap R S (algebraMap V R d) ≠ 0 → IsUnit d)
    (hv : Injective (algebraMap V R))

include hf hs hu hv in
theorem reduce_clears {L : Type} [CommRing L] [Algebra R L]
    [IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L]
    (hi : Injective (algebraMap R L)) {q : B}
    (h : Clears L ((1 : L) ⊗ₜ[R] q)) : Clears S ((1 : S) ⊗ₜ[R] q) := by
  apply specialize hs
  intro f
  obtain ⟨⟨_,d,hd,rfl⟩,x,hx⟩ :=
    generic_trace (Algebra.algebraMapSubmonoid R V⁰) hi h f
  obtain ⟨y,hy⟩ := saturated hf hs (reduced_injective S (S ⊗[R] B)) hu hv
    (f.comp (LinearMap.mulLeft R q)) d (mem_nonZeroDivisors_iff_ne_zero.mp hd) x hx
  exact ⟨y,fun b => DFunLike.congr_fun hy b⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
