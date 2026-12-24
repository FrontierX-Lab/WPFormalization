import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVertical

/-! Vertical and horizontal tests for the chartwise pushforward. -/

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
open Forget

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs} {F : Descent.MarkedMap S R}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}

namespace Aligned

variable (J : Aligned F.map U V D (dimension_succ hr)) (ho : Oriented D)
open AtlasUnion
include J ho

set_option maxHeartbeats 1250000 in
-- Extract the degree from the vertical integral of the actual curvature.
theorem of_vertical {L : OpenComplexLineFrames (realDiagram S)}
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ)
    (hv : ∀ j, ∀ᵐ x, (∑ i, ∫ y, verticalDensity (dimension_succ hr) V D
      c.curvature i j (x, y) ∂parameterMeasure) = r * (U.normalized R j).realWeight x) :
    Descent.HasDegree F U V c r := by
  intro x
  refine Submodule.Quotient.induction_on ((realDiagram R).exactForms (2 * WP.dimension g n))
    x ?_
  intro α
  let β : (realDiagram S).closedForms 2 := ⟨c.curvature, c.differential_curvature⟩
  have hd : 1 + WP.dimension g n = WP.dimension g (n + 1) := by
    rw [dimension_succ hr, add_comm]
  change (realDiagram S).integrateEven _ (V.pair S)
      (incForm S 1 β * F.map.pull (incForm R _ α)) =
    r * (realDiagram R).integrateEven _ (U.pair R) (incForm R _ α)
  rw [J.projected ho hd β α, FibreCharts.single_top R U α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv j] with y hy
  let A := α.val.val (U.normalized R j).target y
  let t := A (Pi.basisFun ℝ (Fin (2 * WP.dimension g n)))
  refine Eq.trans (b := ∑ i, ∫ w, t * verticalDensity (dimension_succ hr) V D
    c.curvature i j (y,w) ∂parameterMeasure) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun w =>
      @local_top _ _ _ _ _ _ _ _ _ _ (dimension_succ hr) (dimension_succ hr) V D
        c.curvature i j (y,w) A)
  simp only [integral_const_mul, ← Finset.mul_sum]
  rw [hy,coefficient]
  unfold t A
  change _ = r * ((U.normalized R j).realWeight y *
    α.val.val (U.normalized R j).target y (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))))
  ring

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
