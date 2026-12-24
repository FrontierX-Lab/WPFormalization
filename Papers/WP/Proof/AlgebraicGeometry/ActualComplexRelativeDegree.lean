import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionDivisors

/-! Relative degree along the forgetful curve tested on top-degree classes of the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))


variable (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)
local notation "IC" => OpenSmoothChartArrows.integrateEven (realDiagram S)
   (WP.dimension g (n + 1)) (V.pair S)
local notation "ID" => OpenSmoothChartArrows.integrateEven (realDiagram R)
   (WP.dimension g n) (U.pair R)
local notation "E" => exceptionConnection a b F
local notation "inc" => DirectSum.of (OpenSmoothChartArrows.evenClass (realDiagram R))
   (WP.dimension g n)


def HasDegree {L : OpenComplexLineFrames (realDiagram S)}
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ) : Prop :=
  ∀ x : (realDiagram R).evenClass (WP.dimension g n),
    IC (c.inEvenRing * F.evenRingPullback (inc x)) = r * ID (inc x)

theorem dimension_succ (hr : 2 < 2 * g + n) :
    WP.dimension g (n + 1) = WP.dimension g n + 1 := by
  unfold WP.dimension
  omega

omit [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground] in
theorem pullback_zero (hr : 2 < 2 * g + n) (x : (realDiagram R).evenCohomologyRing) :
    IC (F.evenRingPullback x) = 0 :=
  F.integral_pullback_zero (V.pair S) (dimension_succ hr) x

omit [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground] in
theorem integral_degree (hr : 2 < 2 * g + n) {L : OpenComplexLineFrames (realDiagram S)}
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ) (hd : HasDegree F U V c r)
    (x : (realDiagram R).evenCohomologyRing) :
    IC (c.inEvenRing * F.evenRingPullback x) = r * ID x :=
  F.integral_pullback_degree (V.pair S) (U.pair R) (dimension_succ hr) c.firstChernQuotient r hd x

theorem integral_section (hr : 2 < 2 * g + n)
    (hs : ∀ i, HasDegree F U V (E i) 1) (i : Fin n) (x : (realDiagram R).evenCohomologyRing) :
    IC ((E i).inEvenRing * F.evenRingPullback x) = ID x :=
  (integral_degree F U V hr (E i) 1 (hs i) x).trans (one_mul _)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
