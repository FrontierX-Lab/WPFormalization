import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedPull

/-! Evaluate the pulled-back logarithmic monomials in the actual joint atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Forget.Descent WP.External.TopPairing
open Collision (prepend lower stable_succ string_algebra dilaton_algebra)


variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs} {A : DetFrames P} {B : DetFrames Q}
    (F : MarkedMap S R)
    (U : FiniteCover P N) (V : FiniteCover Q M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S)
    (t : AtlasUnion.LogConnection R A) (w : AtlasUnion.LogConnection S B)
local notation "IC" => OpenSmoothChartArrows.integrateEven (realDiagram S)
   (WP.dimension g (n + 1)) (V.pair S)
local notation "ID" => OpenSmoothChartArrows.integrateEven (realDiagram R)
   (WP.dimension g n) (U.pair R)
local notation "E" => exceptionConnection a b F

variable (D : Divisors F) (hr : 2 < 2 * g + n)
    (h : w.inEvenRing = F.map.pull t.inEvenRing + (b 0).inEvenRing)
    (m : ℕ) (d : Fin n → ℕ)
include hr D h

theorem pull_string_pairing (hs : ∀ i, HasDegree F U V (E i) 1) :
    AtlasUnion.pairing S V w b (mixedPull 0 m d) =
      ∑ i, if d i = 0 then 0 else AtlasUnion.pairing R U t a (AtlasUnion.monomial m (lower d i)) :=
  @mixedPull_string n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.map.pull (fun i => (a i).inEvenRing)
    (fun i => (E i).inEvenRing) (D.cross U V a b) d (fun i => (b i).inEvenRing)
    (retained a b F) (D.self U V a b) (ID).toAddMonoidHom (IC).toAddMonoidHom
    t.inEvenRing w.inEvenRing h m (pullback_zero F V hr) (integral_section F U V a b hr hs)

theorem pull_dilaton_pairing (hd : HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + n)) :
    AtlasUnion.pairing S V w b (mixedPull 1 m d) =
      (2 * (g : ℝ) - 2 + n) * AtlasUnion.pairing R U t a (AtlasUnion.monomial m d) :=
  @mixedPull_dilaton n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.map.pull (fun i => (a i).inEvenRing)
    (fun i => (E i).inEvenRing) (D.cross U V a b) d (fun i => (b i).inEvenRing)
    (retained a b F) (D.self U V a b) (ID).toAddMonoidHom (IC).toAddMonoidHom
    t.inEvenRing w.inEvenRing h m (D.fresh U V a b) _ (integral_degree F U V hr _ _ hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
