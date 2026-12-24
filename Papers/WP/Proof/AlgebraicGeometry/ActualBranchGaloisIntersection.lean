import Papers.WP.Proof.AlgebraicGeometry.ActualBranchHorizontalLattice

/-! Finite normalization by intersecting a horizontal chart with a geometric valuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V A U C F L K : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [IsIntegrallyClosed A]
    [CommRing U] [IsDomain U] [IsIntegrallyClosed U] [Algebra A U]
    [CommRing C] [IsDomain C] [ValuationRing C] [Algebra ℂ C] [Algebra A C]
    [Field F] [Algebra A F] [Algebra V F] [IsScalarTower V A F] [IsFractionRing A F]
    [Module.IsTorsionFree V F] [Algebra C F] [IsFractionRing C F]
    [Algebra U F] [IsFractionRing U F]
    [Field L] [Algebra A L] [Algebra U L] [Algebra C L] [Algebra F L]
    [IsScalarTower A U L] [IsScalarTower A C L] [IsScalarTower A F L]
    [IsScalarTower C F L] [IsScalarTower U F L]
    [Field K] [IsAlgClosed K] [FiniteDimensional F L] [IsGalois F L]

theorem galois_intersection (M : Submonoid A) [IsLocalization M C]
    (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A U (algebraMap V A a)))
    (ι : K →+* F) (hs : ∀ b : F,
      ∃ (c : K) (u : C), IsUnit u ∧ algebraMap C F u * ι c = b)
    (h : ∀ b : F, b ∈ Set.range (algebraMap U F) → b ∈ Set.range (algebraMap C F) →
      b ∈ Set.range (algebraMap A F)) :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨I, _, u, v, hu, hv', he⟩ := integral_trace_frame (L := L) M ι hs
  let f : L →ₗ[A] I → F := LinearMap.pi (fun i =>
    ((Algebra.trace F L).restrictScalars A).comp (LinearMap.mulLeft A (v i)))
  have hf : Function.Injective f := by
    intro x y he'
    refine (he x).trans (Eq.trans ?_ (he y).symm)
    exact Finset.sum_congr rfl fun i _ => congrArg
      (fun c => u i * algebraMap F L c) (congrFun he' i)
  apply horizontal_lattice hv f hf
  intro x hx
  constructor
  · intro hx' i
    exact IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (L := F) ((hv' i).mul hx'))
  · intro h'
    exact integral_intersection h hx (vertical_by_trace u v hu he h')

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
