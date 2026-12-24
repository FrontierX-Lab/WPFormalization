import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSquare

/-! The two projection tests in ordinary product coordinates. The choice of inverse
branches is independent of the Chern representatives. -/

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

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}
    (J : Adapted F U V D (dimension_succ hr)) (ho : Oriented D)

open AtlasUnion

def LocalSquare (hr : 2 < 2 * g + n) (V : FiniteCover Q M) (U : FiniteCover P N)
    (D : Subdivision (WP.dimension g (n + 1)) M N)
    (β : (realDiagram S).forms 4) (γ : (realDiagram R).forms 2) : Prop :=
  ∀ (i : ℕ) (hi : 1 + i = WP.dimension g n) (j : Fin N), ∀ᵐ x,
    ∀ A : OpenSmoothChartArrows.ModelForm (RealModel (WP.dimension g n)) (2 * i),
    (∑ l, ∫ y, localDensity (dimension_succ hr) V D (q := 2 * i)
      (by rw [dimension_succ hr, ← hi]; omega) β l j (x, y) A ∂parameterMeasure) =
    (U.normalized R j).realWeight x *
      actualRealContinuousWedge 2 (2 * i) (γ.val (U.normalized R j).target x) A
        (fun k => Pi.basisFun ℝ (Fin (2 * WP.dimension g n))
          (Fin.cast (by rw [← hi]; omega) k))

include J ho

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem Adapted.hasDegree {L : OpenComplexLineFrames (realDiagram S)}
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ)
    (hv : ∀ j, ∀ᵐ x, (∑ i, ∫ y, verticalDensity (dimension_succ hr) V D
      c.curvature i j (x, y) ∂parameterMeasure) = r * (U.normalized R j).realWeight x) :
    HasDegree F U V c r := by
  apply J.charts.degree_of_density hr
  intro j
  filter_upwards [hv j] with x hx
  exact (J.vertical_moment ho c.curvature j x).trans hx

theorem Adapted.squareTest {A : DetFrames P} (b : Connections S) (t : LogConnection R A)
    (β : (realDiagram S).closedForms 4) (γ : (realDiagram R).closedForms 2)
    (hβ : (b 0).inEvenRing ^ 2 = incForm S 2 β) (hγ : t.inEvenRing = incForm R 1 γ)
    (hs : LocalSquare hr V U D β.val γ.val) : SquareTest F U V b t := by
  apply J.charts.square_of_representatives b t hr β γ hβ hγ
  intro i hi j
  filter_upwards [hs i hi j] with x hx
  intro α
  refine Eq.trans ?_ (hx α)
  exact Finset.sum_congr rfl fun k _ =>
    integral_congr_ae (Eventually.of_forall fun y => J.density_eq ho _ β.val k j (x, y) α)

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
