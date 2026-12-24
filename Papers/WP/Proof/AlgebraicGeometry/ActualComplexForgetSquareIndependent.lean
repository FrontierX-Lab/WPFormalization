import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRelativeDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLogProjection

/-! Only the classes of the corrected representatives enter the square test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent

open WP.External.TopPairing Pieces
open Collision (dimension_succ)


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    (F : MarkedMap S R)


variable (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)
local notation "IC" => OpenSmoothChartArrows.integrateEven (realDiagram S)
   (WP.dimension g (n + 1)) (V.pair S)
local notation "ID" => OpenSmoothChartArrows.integrateEven (realDiagram R)
   (WP.dimension g n) (U.pair R)
local notation "E" => exceptionConnection a b F
local notation "inc" => DirectSum.of (OpenSmoothChartArrows.evenClass (realDiagram R))
   (WP.dimension g n)



open AtlasUnion

theorem square_change {A : DetFrames P} (c : Connections S) (t w : LogConnection R A) :
    SquareTest F U V b t ↔ SquareTest F U V c w := by
  have he : (b 0).inEvenRing = (c 0).inEvenRing :=
    congrArg (DirectSum.of _ 1) ((b 0).firstChernQuotient_eq (c 0))
  have ht : t.inEvenRing = w.inEvenRing :=
    congrArg (DirectSum.of _ 1) (t.firstChernQuotient_eq w)
  unfold SquareTest
  rw [he,ht]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
