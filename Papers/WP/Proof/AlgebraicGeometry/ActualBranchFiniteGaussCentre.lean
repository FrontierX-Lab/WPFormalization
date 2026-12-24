import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGaussCentre

/-! Every closed-fibre component of the stable target admits a finite normalization
in every finite extension of its valued function field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open IsLocalRing TopologicalSpace

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    {K : Type} [Field K] [IsAlgClosed K] [Algebra V K] {g n : ℕ}
    {T : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n}

omit [IsDomain V] [ValuationRing V] in
theorem gauss_finite {x : T.prestable.curve} (C : ActualStableGaussCentre K T x)
    (L : Type) [Field L] [Algebra C.L L] [Algebra C.B L] [IsScalarTower C.B C.L L]
    [FiniteDimensional C.L L] :
    Module.Finite C.B (integralClosure C.B L) := by
  let : Algebra ℂ C.B := ((algebraMap V C.B).comp (algebraMap ℂ V)).toAlgebra
  apply component_finite C.B C.L L (algebraMap K C.L)
  intro z
  obtain ⟨c, a, ha, he⟩ := C.factor z
  exact ⟨c, a, ha, (mul_comm _ _).trans he⟩

theorem finite_centre (K : Type) [Field K] [IsAlgClosed K] [Algebra V K] [IsFractionRing V K]
    (T : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (x : genericPoints ↥(T.prestable.projection.fiber (closedPoint V)))
    {U : T.prestable.curve.Opens} (s : Γ(T.prestable.curve, U))
    (hs : T.prestable.projection.fiberι (closedPoint V) x.val ∈ T.prestable.curve.basicOpen s) :
    ∃ C : ActualStableGaussCentre K T (T.prestable.projection.fiberι (closedPoint V) x.val),
      (∃ hu : C.b ⁻¹ᵁ U = ⊤, IsUnit (affineTargetSectionMap C.b hu s)) ∧
      ∀ (L : Type) [Field L] [Algebra C.L L] [Algebra C.B L] [IsScalarTower C.B C.L L]
        [FiniteDimensional C.L L], Module.Finite C.B (integralClosure C.B L) := by
  obtain ⟨C, hC⟩ := actualStableGaussCentre_exists K T x s hs
  exact ⟨C, hC, fun L _ _ _ _ _ => gauss_finite C L⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
