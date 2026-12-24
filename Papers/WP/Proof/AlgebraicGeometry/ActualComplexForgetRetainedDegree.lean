import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRelativeDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLogProjection

/-! Replace the exceptional degree by the ordinary degree of a retained marking. -/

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



variable {L : OpenComplexLineFrames (realDiagram S)}

omit [∀ j, LocallyOfFiniteType (Z j).ground] in
theorem degree_change (c c' : OpenComplexLineConnection (realDiagram S) L) (r : ℝ) :
    HasDegree F U V c r ↔ HasDegree F U V c' r := by
  have he : c.inEvenRing = c'.inEvenRing := congrArg (DirectSum.of _ 1)
    (c.firstChernQuotient_eq c')
  unfold HasDegree
  rw [he]

private theorem cancel_source {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (I : B →+ ℝ) (v : ∀ x, I (f x) = 0) {u b : B} {a : A} (e : b = f a + u) (x : A) :
    I (b * f x) = I (u * f x) := by
  rw [e,add_mul,map_add,← map_mul,v,zero_add]

set_option synthInstance.maxHeartbeats 140000 in
-- Use the given even ring structures.
set_option maxHeartbeats 1600000 in
-- Reassemble a product of base classes before applying dimension vanishing.
theorem retained_degree (hr : 2 < 2 * g + n) (i : Fin n) (r : ℝ) :
    HasDegree F U V (E i) r ↔ HasDegree F U V (b i.succ) r := by
  have he (x : (realDiagram R).evenCohomologyRing) :
      IC ((b i.succ).inEvenRing * F.map.pull x) = IC ((E i).inEvenRing * F.map.pull x) :=
    @cancel_source _ _ (realDiagram R).evenCohomologyCommRing
      (realDiagram S).evenCohomologyCommRing F.map.pull (IC).toAddMonoidHom
      (pullback_zero F V hr) _ _ _ (retained a b F i) x
  unfold HasDegree
  simp_rw [he]


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Descent
