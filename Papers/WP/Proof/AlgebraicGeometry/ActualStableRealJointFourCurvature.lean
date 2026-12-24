import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCotangent

/-! The four-point genus-zero number as a single real curvature integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
open Pieces MeasureTheory
variable (hr : 2 < 2 * (0 : ℕ) + 4) {ι : Type} {Y : ι → Family 0 4}
    [∀ i, LocallyOfFiniteType (Y i).ground]
    {P : Pieces Y 1} (R : P.Pairs) (hY : StableMarkedFamilyOver.chartAtlas Y)
    {N : ℕ} (U : FiniteCover P N)


private theorem one_prod {A : Type} [CommRing A] (p : Fin 4 → A) :
    FullInclusion.product p (![1, 0, 0, 0] : Fin 4 → ℕ) = p 0 := by
  simp [FullInclusion.product, Fin.prod_univ_succ]

private theorem integrate_two {I A : Type} (C : OpenSmoothChartArrows I A (RealModel 1))
    (u : C.evenClass 1 →ₗ[ℝ] ℝ) (b : C.evenClass 1) :
    C.integrateEven 1 u (DirectSum.of C.evenClass 1 b) = u b := by
  change u (DirectSum.component ℝ ℕ C.evenClass 1 (DirectSum.lof ℝ ℕ C.evenClass 1 b)) = u b
  rw [DirectSum.component.of,dite_eq_left rfl]

include hY in
theorem actual_four_pair (a : AtlasUnion.Connections R) :
    actualMixed hr 0 (![1, 0, 0, 0] : Fin 4 → ℕ) = U.pair R (a 0).firstChernQuotient := by
  rw [actualMixed_cotangent hr R hY U a]
  unfold AtlasUnion.cotangent FullInclusion.degree
  rw [one_prod]
  exact integrate_two (realDiagram R) (U.pair R) _

include hY in
theorem actual_four_curvature (a : AtlasUnion.Connections R) :
    actualMixed hr 0 (![1, 0, 0, 0] : Fin 4 → ℕ) =
      ∑ i, ∫ z, (U.normalized R i).realWeight z *
        (a 0).curvature.val (U.piece i).target z (Pi.basisFun ℝ (Fin 2)) := by
  rw [actual_four_pair hr R hY U a]
  exact U.pair_mk R ⟨(a 0).curvature, (a 0).differential_curvature⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
