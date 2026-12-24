import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceClosedDown
/-! Finite projections are free at a reduced valuation fibre admitting going down. -/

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

variable {B : Type} [CommRing B] [Algebra R B] [Module.Finite R B] [IsReduced B]
    [IsDomain R] [IsDomain S] [IsLocalRing R] [ValuationRing S]
    [Algebra.HasGoingDown R B] [IsReduced (S ⊗[R] B)]
    (hs : Surjective (algebraMap R S))

omit [IsReduced B] [IsDomain R] [IsLocalRing R] in
include hs in
theorem special_free :
    Free S (S ⊗[R] B) := by
  let _ : Algebra.HasGoingDown S (S ⊗[R] B) := closed_going_down hs
  exact reduced_free

include M hz hs in
theorem chart_free : Free R B := by
  let _ : Free S (S ⊗[R] B) := special_free hs
  let _ : Module.IsTorsionFree R B := reduced_torsion_free
  apply free_of_fibre (chart_factor M hz) _ hs
  intro d hd b hb
  have hM : M ≤ V[X]⁰ := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    rintro rfl
    exact (IsLocalization.map_units R (⟨0,hx⟩ : M)).ne_zero (map_zero _)
  have hn : algebraMap V R d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply V V[X] R]
    intro e
    apply hd
    apply C_injective
    apply IsLocalization.injective R hM
    rw [map_zero,map_zero]
    exact e
  exact (smul_eq_zero.mp hb).resolve_left hn

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
