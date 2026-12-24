import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProduct

/-! The degree on all top classes follows from a single local scalar equation per chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibreCharts

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [SFinite ρ]
    {U : FiniteCover P N} {V : FiniteCover Q M}
    (D : FibreCharts F U V ρ)

variable {L : OpenComplexLineFrames (realDiagram S)}

def DegreeDensity (hr : 2 < 2 * g + n)
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ) : Prop :=
  ∀ j, ∀ᵐ x, D.moment (q := 2 * WP.dimension g n) (p := 2)
    (by rw [dimension_succ hr]; omega) c.curvature j x (orientation (WP.dimension g n)) =
    r * (U.normalized R j).realWeight x

set_option maxHeartbeats 1000000 in
-- Pass to a represented top-degree class and compare the chart coefficients.
theorem degree_of_density (hr : 2 < 2 * g + n)
    (c : OpenComplexLineConnection (realDiagram S) L) (r : ℝ)
    (he : D.DegreeDensity hr c r) : HasDegree F U V c r := by
  intro x
  refine Submodule.Quotient.induction_on ((realDiagram R).exactForms (2 * WP.dimension g n))
    x ?_
  intro α
  let β : (realDiagram S).closedForms 2 := ⟨c.curvature, c.differential_curvature⟩
  have hd : 1 + WP.dimension g n = WP.dimension g (n + 1) := by
    rw [dimension_succ hr, add_comm]
  change (realDiagram S).integrateEven _ (V.pair S)
      (incForm S 1 β * F.evenRingPullback (incForm R _ α)) =
    r * (realDiagram R).integrateEven _ (U.pair R) (incForm R _ α)
  rw [D.projected hd β α, single_top R U α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he j] with y hy
  rw [D.moment_top, show β.val = c.curvature from rfl, hy, coefficient]
  change _ = r * ((U.normalized R j).realWeight y *
    α.val.val (U.normalized R j).target y (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))))
  ring

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
