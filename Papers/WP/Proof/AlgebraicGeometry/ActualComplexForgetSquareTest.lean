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

variable {A : DetFrames P} (b : Connections S) (t : LogConnection R A)

theorem of_matrix (β : (realDiagram S).closedForms 4)
    (γ : (realDiagram R).closedForms 2)
    (hβ : (b 0).inEvenRing ^ 2 = incForm S 2 β) (hγ : t.inEvenRing = incForm R 1 γ)
    (ht : MatrixTest (dimension_succ hr) V U D β.val γ.val) : Descent.SquareTest F U V b t := by
  intro i hi x
  refine Submodule.Quotient.induction_on ((realDiagram R).exactForms (2 * i)) x ?_
  intro α
  have hd : 2 + i = WP.dimension g (n + 1) := by
    rw [dimension_succ hr]
    omega
  change (realDiagram S).integrateEven _ (V.pair S)
      ((b 0).inEvenRing ^ 2 * F.map.pull (incForm R i α)) =
    (realDiagram R).integrateEven _ (U.pair R) (t.inEvenRing * incForm R i α)
  rw [hβ, hγ, J.projected ho hd β α, product_integral R U hi γ α]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [test_coefficient (dimension_succ hr) V U D β.val γ.val ht
    (q := 2 * i) (by omega) (by rw [dimension_succ hr]; omega) j] with y hy
  exact hy (α.val.val (U.normalized R j).target y)

theorem of_curvature
    (ht : MatrixTest (dimension_succ hr) V U D
      ((realDiagram S).wedge (b 0).curvature (b 0).curvature) t.curvature) :
    Descent.SquareTest F U V b t :=
  J.of_matrix (hr := hr) ho b t _ ⟨t.curvature, t.differential_curvature⟩
    (FibreCharts.square_form S (b 0)) rfl ht

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
