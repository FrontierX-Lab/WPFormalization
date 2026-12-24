import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteReduced

/-! Going down for reducible integral covers whose components dominate a normal target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsIntegrallyClosed A] [Algebra.IsIntegral A B]

theorem going_down (h : ∀ a : A, a ≠ 0 → algebraMap A B a ∈ nonZeroDivisors B) :
    Algebra.HasGoingDown A B := by
  constructor
  intro p _ Q _ hp
  obtain ⟨I, hI, hIQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ Q)
  have : I.IsPrime := hI.1.1
  have : Algebra.IsIntegral A (B ⧸ I) :=
    Algebra.IsIntegral.of_surjective _ (Ideal.Quotient.mkₐ_surjective A I)
  have : FaithfulSMul A (B ⧸ I) := by
    apply (faithfulSMul_iff_algebraMap_injective A _).mpr
    rw [RingHom.injective_iff_ker_eq_bot]
    apply eq_bot_iff.mpr
    intro a ha
    have he : algebraMap A B a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    by_contra hn
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes he hI (h a hn)
  let q := Q.map (Ideal.Quotient.mk I)
  have : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hIQ)
  have hq : q.under B = Q := by
    rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, Ideal.comap_map_of_surjective' _
      Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hIQ]
  have hp' : p < q.under A := by rw [← Ideal.under_under (B := B), hq]; exact hp
  obtain ⟨P, hP, hP', he⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q hp'
  refine ⟨P.under B, (Ideal.comap_mono hP.le).trans_eq hq, inferInstance, ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under_under]
  exact (Ideal.liesOver_iff P p).mp he


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
