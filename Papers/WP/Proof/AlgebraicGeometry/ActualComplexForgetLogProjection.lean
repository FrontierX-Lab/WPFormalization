import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraded
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisors
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLogProjectionPairing

/-! Logarithmic projection by a comparison on chart germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent

open WP.External.TopPairing Pieces
open Collision (markedLine dimension_succ)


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

open AtlasUnion
variable {A : DetFrames P} {B : DetFrames Q} (t : LogConnection R A)
    (w : LogConnection S B)

def SquareTest : Prop :=
  ∀ i, 1 + i = WP.dimension g n → ∀ x : (realDiagram R).evenClass i,
    IC ((b 0).inEvenRing ^ 2 *
      F.map.pull (DirectSum.of (realDiagram R).evenClass i x)) =
    ID (t.inEvenRing * DirectSum.of (realDiagram R).evenClass i x)

structure LogIso (F : MarkedMap S R) (A : DetFrames P) (B : DetFrames Q) where
  agree : F.map.Matches (detReal R A)
  compare : OpenComplexLineFrameIso (detReal S B) (agree.line.tensor (markedLine S 0))

set_option synthInstance.maxHeartbeats 155000 in
-- Compare the additive class of the tensor product in the common quotient ring.
set_option maxHeartbeats 1600000 in
-- The Chern representative for the local pullback descends to the given line.
theorem logarithmic (L : LogIso F A B) :
    w.inEvenRing = F.map.pull t.inEvenRing + (b 0).inEvenRing := by
  have ht := L.compare.firstChernQuotient_eq w ((L.agree.connection t).tensor (b 0))
  rw [OpenComplexLineConnection.firstChernQuotient_tensor] at ht
  rw [← L.agree.chern]
  unfold OpenComplexLineConnection.inEvenRing
  rw [ht,map_add]

variable (D : Divisors F) (hr : 2 < 2 * g + n)

include D hr in
theorem log_projection (L : LogIso F A B) (hs : SquareTest F U V b t)
    (m : ℕ) (d : Fin n → ℕ) :
    pairing R U t a (AtlasUnion.monomial (m + 1) d) = pairing S V w b (inserted m d) :=
  @projection_algebra n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.map.pull (fun i => (a i).inEvenRing)
    (fun i => (b i).inEvenRing) (fun i => (E i).inEvenRing)
    (retained a b F) (D.fresh U V a b) t.inEvenRing w.inEvenRing
    (logarithmic F b t w L)
    (ID).toAddMonoidHom (IC).toAddMonoidHom
    (F.map.integral_pullback_square (V.pair S) (U.pair R) (dimension_succ hr)
      (b 0).firstChernQuotient t.firstChernQuotient hs) m d

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
