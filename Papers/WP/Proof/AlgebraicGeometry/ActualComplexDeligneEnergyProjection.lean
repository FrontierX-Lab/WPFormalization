import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergyCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMatrixProjection

/-! A scalar Hessian comparison against the fibre integrals gives the logarithmic
square projection with any connection on the actual determinant line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

open MeasureTheory Metric

open WP.External.TopPairing Collision Collision.FibrePatch

section Matrix

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {k : DetFrames P}
    {C : Charts k u v} (T : Potentials C)

/-- A number in holomorphic coordinates with the ordered real basis on the source. -/
def entry (i : Index Y) (z : RealModel d) (a b : Fin (2 * d)) : ℝ :=
  ((realDiagram R).chart i).indicator (fun x =>
    let h := T.value ((changeMap R).onIndex i)
    let p := (changeMap R).onChart i x
    let U := fderiv ℝ ((changeMap R).onChart i) x (Pi.basisFun ℝ (Fin (2 * d)) a)
    let V := fderiv ℝ ((changeMap R).onChart i) x (Pi.basisFun ℝ (Fin (2 * d)) b)
    (4 * Real.pi)⁻¹ * (fderiv ℝ (fun y => fderiv ℝ h y (Hermitian.J d V)) p U -
      fderiv ℝ (fun y => fderiv ℝ h y (Hermitian.J d U)) p V)) z

theorem entry_curvature (i : Index Y) (z : RealModel d) (a b : Fin (2 * d)) :
    entry R T i z a b = (T.connection R).curvature.val i z
      ![Pi.basisFun ℝ (Fin (2 * d)) a, Pi.basisFun ℝ (Fin (2 * d)) b] := by
  by_cases hz : z ∈ (realDiagram R).chart i
  · rw [entry, Set.indicator_of_mem hz, T.coefficient R hz]
    rfl
  · rw [entry, Set.indicator_of_notMem hz, (T.connection R).curvature.property.2.1 i z hz]
    rfl

end Matrix

variable {g n M N u v : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}
    (J : Adapted F U V D (dimension_succ hr)) (ho : Oriented D)

open AtlasUnion

variable {A : DetFrames P} {C : Charts A u v} (T : Potentials C)
    (b : Connections S) (t : LogConnection R A)

include J ho in
theorem square
    (ht : let β := (realDiagram S).wedge (b 0).curvature (b 0).curvature
      ∀ j, ∀ᵐ x, SummableAt (dimension_succ hr) V D β j x ∧ ∀ i l,
      entries (dimension_succ hr) V D β j x i l =
        (U.normalized R j).realWeight x * entry R T (U.normalized R j).target x i l) :
    SquareTest F U V b t := by
  apply J.square_of_matrix (hr := hr) ho b t _
    ⟨(T.connection R).curvature, (T.connection R).differential_curvature⟩
    (FibreCharts.square_form S (b 0))
    (congrArg (DirectSum.of _ 1) (t.firstChernQuotient_eq (T.connection R)))
  intro j
  filter_upwards [ht j] with x hx
  exact ⟨hx.1, fun i l => (hx.2 i l).trans (congrArg _ (entry_curvature R T _ x i l))⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
