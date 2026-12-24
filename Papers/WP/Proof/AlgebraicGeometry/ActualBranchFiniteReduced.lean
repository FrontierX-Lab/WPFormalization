import Papers.WP.Proof.AlgebraicGeometry.ActualBranchMinimalPrimes

/-! Finiteness for reduced integral covers over a finite type base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] [_root_.IsReduced B]
    (K : Type) [Field K] [CharZero K] [Algebra K A] [Algebra.FiniteType K A]

include K in
theorem FiniteLifts.of_reduced (h : FiniteLifts A B) : Module.Finite A B := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let I := minimalPrimes B
  have : Finite I := h.minimal.to_subtype
  have ht (P : I) : Module.Finite A (B ⧸ P.val) := by
    have : P.val.IsPrime := P.property.1.1
    have : Algebra.IsIntegral A (B ⧸ P.val) :=
      Algebra.IsIntegral.of_surjective _ (Ideal.Quotient.mkₐ_surjective A P.val)
    exact (h.quotient P.val).of_domain K
  let e := AlgHom.pi fun P : I => Ideal.Quotient.mkₐ A P.val
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hm : b ∈ sInf (minimalPrimes B) := by
      apply Ideal.mem_sInf.mpr
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hb (⟨P, hP⟩ : I))
    rw [show sInf (minimalPrimes B) = nilradical B from Ideal.sInf_minimalPrimes,
      nilradical_eq_zero] at hm
    exact hm
  exact Module.Finite.of_injective e.toLinearMap he


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
