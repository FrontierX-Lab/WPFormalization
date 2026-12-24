import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceClearing

/-! The trace tests have coefficients integral over the original chart. -/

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
variable {A : Type} [CommRing A] [Algebra A F] [Algebra A L] [IsScalarTower A F L]
    [Algebra A C] [IsScalarTower A C L]

theorem integral_trace_frame (M : Submonoid A) [IsLocalization M C]
    (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : C), IsUnit u ∧ algebraMap C F u * ι c = b) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → L),
      (∀ i, _root_.IsIntegral C (u i)) ∧ (∀ i, _root_.IsIntegral A (v i)) ∧
      ∀ x : L, x = ∑ i, u i * algebraMap F L (Algebra.trace F L (v i * x)) := by
  obtain ⟨I, _, u, v, hu, hv, he⟩ := vertical_trace_dual (L := L) ι hs
  choose a b ha hb he' using fun i => clear_trace (F := F) M (hu i) (hv i)
  refine ⟨I, inferInstance, a, b, ha, hb, fun x => (he x).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => he' i x

omit [FiniteDimensional F L] [IsGalois F L] [IsDomain C] [ValuationRing C] [Algebra ℂ C]
  [Algebra C F] [IsFractionRing C F] [IsScalarTower C F L] in
theorem vertical_by_trace {I : Type} [Fintype I] (u v : I → L)
    (hu : ∀ i, _root_.IsIntegral C (u i))
    (he : ∀ x : L, x = ∑ i, u i * algebraMap F L (Algebra.trace F L (v i * x)))
    {x : L} (h : ∀ i, ∃ a : A, algebraMap A F a = Algebra.trace F L (v i * x)) :
    _root_.IsIntegral C x := by
  rw [he x]
  change (∑ i, u i * algebraMap F L (Algebra.trace F L (v i * x))) ∈ integralClosure C L
  apply Subalgebra.sum_mem
  intro i _
  obtain ⟨a, ha⟩ := h i
  rw [← ha, ← IsScalarTower.algebraMap_apply A F L, IsScalarTower.algebraMap_apply A C L]
  exact (hu i).mul isIntegral_algebraMap

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
