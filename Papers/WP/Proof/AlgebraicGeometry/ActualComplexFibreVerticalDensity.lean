import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreLocalWedge

/-! The first fibre moment is an ordinary integral of the vertical curvature evaluated
on the real and imaginary coordinate directions of the inverse branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N}

def verticalDensity (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (z : Column d) : ℝ :=
  let B := D.patch i j z.2.1
  let u := V.normalized S i
  B.dom.indicator (fun x =>
    (B.share (B.fn x) : ℝ) * u.realWeight (B.fn x) *
    β.val u.target (B.fn x) (fun l => B.deriv x (vertical h l))) (coordinates h (z.1,z.2.2))

theorem vertical_formula (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (β : (realDiagram S).forms 2) (i : Fin M) (j : Fin N) (z : Column d) :
    localDensity h V D (q := 2 * d) (by omega) β i j z (FibreCharts.orientation d) =
      verticalDensity h V D β i j z := by
  unfold localDensity verticalDensity
  dsimp only
  by_cases hx : coordinates h (z.1,z.2.2) ∈ (D.patch i j z.2.1).dom
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, vertical_top h]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

variable {h : e = d + 1}

theorem Adapted.vertical_moment (J : Adapted F U V D h) (ho : Oriented D)
    (β : (realDiagram S).forms 2) (j : Fin N) (x : RealModel d) :
    J.charts.moment (q := 2 * d) (by omega) β j x (FibreCharts.orientation d) =
    ∑ i, ∫ y, verticalDensity h V D β i j (x,y) ∂parameterMeasure := by
  unfold FibreCharts.moment
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y =>
    (J.density_eq ho _ β i j (x,y) _).trans (vertical_formula h V D β i j (x,y)))

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
