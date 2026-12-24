import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProduct

/-! The fibre square and the determinant curvature are compared on alternating tensors
pointwise. Either closed form may be replaced by a cohomologous representative. -/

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
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [SFinite ρ]
    {U : FiniteCover P N} {V : FiniteCover Q M}
    (D : FibreCharts F U V ρ)

open AtlasUnion

def SquareDensity (hr : 2 < 2 * g + n)
    (β : (realDiagram S).forms 4) (γ : (realDiagram R).forms 2) : Prop :=
  ∀ (i : ℕ) (hi : 1 + i = WP.dimension g n) (j : Fin N), ∀ᵐ x,
    ∀ A : OpenSmoothChartArrows.ModelForm (RealModel (WP.dimension g n)) (2 * i),
      D.moment (p := 4) (q := 2 * i) (by rw [dimension_succ hr, ← hi]; omega) β j x A =
      (U.normalized R j).realWeight x *
        actualRealContinuousWedge 2 (2 * i) (γ.val (U.normalized R j).target x) A
          (fun k => Pi.basisFun ℝ (Fin (2 * WP.dimension g n))
            (Fin.cast (by rw [← hi]; omega) k))

variable {A : DetFrames P} (b : Connections S) (t : LogConnection R A)

set_option maxHeartbeats 1200000 in
-- Compare the weighted chart densities for an arbitrary closed representative of the test.
theorem square_of_representatives (hr : 2 < 2 * g + n)
    (β : (realDiagram S).closedForms 4) (γ : (realDiagram R).closedForms 2)
    (hβ : (b 0).inEvenRing ^ 2 = incForm S 2 β)
    (hγ : t.inEvenRing = incForm R 1 γ)
    (he : D.SquareDensity hr β.val γ.val) : SquareTest F U V b t := by
  intro i hi x
  refine Submodule.Quotient.induction_on ((realDiagram R).exactForms (2 * i)) x ?_
  intro α
  have hd : 2 + i = WP.dimension g (n + 1) := by
    rw [dimension_succ hr]
    omega
  change (realDiagram S).integrateEven _ (V.pair S)
      ((b 0).inEvenRing ^ 2 * F.evenRingPullback (incForm R i α)) =
    (realDiagram R).integrateEven _ (U.pair R) (t.inEvenRing * incForm R i α)
  rw [hβ, hγ, D.projected hd β α, product_integral R U hi γ α]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [he i hi j] with y hy
  exact hy (α.val.val (U.normalized R j).target y)

theorem square_of_density (hr : 2 < 2 * g + n)
    (he : D.SquareDensity hr ((realDiagram S).wedge (b 0).curvature (b 0).curvature)
      t.curvature) : SquareTest F U V b t :=
  D.square_of_representatives b t hr _ ⟨t.curvature, t.differential_curvature⟩
    (square_form S (b 0)) rfl he

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
