import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRelativeDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionExpansion

/-! Integration of the collision relations for a map given on germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent

open WP.External.TopPairing Pieces
open Collision (string_algebra dilaton_algebra prepend lower)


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

variable (D : Divisors F) (hr : 2 < 2 * g + n)

include hr D

theorem string_pairing (hs : ∀ i, HasDegree F U V (E i) 1) (d : Fin n → ℕ) :
    AtlasUnion.cotangent S V b (prepend 0 d) =
      ∑ i, if d i = 0 then 0 else AtlasUnion.cotangent R U a (lower d i) :=
  @string_algebra n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.map.pull (fun i => (a i).inEvenRing)
    (fun i => (E i).inEvenRing) (D.cross U V a b) d (fun i => (b i).inEvenRing)
    (retained a b F) (D.self U V a b) (ID).toAddMonoidHom (IC).toAddMonoidHom
    (pullback_zero F V hr) (integral_section F U V a b hr hs)

theorem dilaton_pairing (hd : HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + n))
    (d : Fin n → ℕ) :
    AtlasUnion.cotangent S V b (prepend 1 d) =
      (2 * (g : ℝ) - 2 + n) * AtlasUnion.cotangent R U a d :=
  @dilaton_algebra n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.map.pull (fun i => (a i).inEvenRing)
    (fun i => (E i).inEvenRing) (D.cross U V a b) d (fun i => (b i).inEvenRing)
    (retained a b F) (D.self U V a b) (ID).toAddMonoidHom (IC).toAddMonoidHom
    (D.fresh U V a b) _ (integral_degree F U V hr _ _ hd)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
