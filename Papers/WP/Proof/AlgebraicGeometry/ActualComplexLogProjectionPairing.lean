import Papers.WP.Proof.AlgebraicGeometry.ActualComplexProjectionMonomials
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStringDilatonMixed

/-! On arbitrary presentations the logarithmic determinant comparison and
the fibre integral of the square imply the single-mark projection formula. -/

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

open AtlasUnion
variable {A : DetFrames P} {B : DetFrames Q} (t : LogConnection R A)
    (w : LogConnection S B)

def SquareTest : Prop :=
  ∀ i, 1 + i = WP.dimension g n → ∀ x : (realDiagram R).evenClass i,
    IC ((b 0).inEvenRing ^ 2 *
      F.evenRingPullback (DirectSum.of (realDiagram R).evenClass i x)) =
    ID (t.inEvenRing * DirectSum.of (realDiagram R).evenClass i x)

abbrev LogIso (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (A : DetFrames P) (B : DetFrames Q) :=
  OpenComplexLineFrameIso (detReal S B)
    ((F.pullbackLineFrames (detReal R A)).tensor (markedLine S 0))

variable (D : Divisors F) (hr : 2 < 2 * g + n)

include D hr in
theorem log_projection (L : LogIso F A B) (hs : SquareTest F U V b t)
    (m : ℕ) (d : Fin n → ℕ) :
    pairing R U t a (AtlasUnion.monomial (m + 1) d) = pairing S V w b (inserted m d) :=
  @projection_algebra n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.evenRingPullback (fun i => (a i).inEvenRing)
    (fun i => (b i).inEvenRing) (fun i => (E i).inEvenRing)
    (retained a b F) (D.fresh U V a b) t.inEvenRing w.inEvenRing
    (F.chern_of_pullback_tensor t (b 0) w L)
    (ID).toAddMonoidHom (IC).toAddMonoidHom
    (F.integral_pullback_square (V.pair S) (U.pair R) (dimension_succ hr)
      (b 0).firstChernQuotient t.firstChernQuotient hs) m d

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
