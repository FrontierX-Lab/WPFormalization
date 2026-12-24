import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSquareTest
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMixedTest

/-! Mixed entries suffice for the forgetful map given by chart germs. -/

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


theorem of_mixed (β : (realDiagram S).closedForms 4)
    (γ : (realDiagram R).closedForms 2)
    (hβ : (b 0).inEvenRing ^ 2 = incForm S 2 β) (hγ : t.inEvenRing = incForm R 1 γ)
    (ht : ∀ j, ∀ᵐ x, mixedAt (dimension_succ hr) V D β.val j x ∧ ∀ a b,
      entries (dimension_succ hr) V D β.val j x a b =
        (U.normalized R j).realWeight x * γ.val.val (U.normalized R j).target x
          ![Pi.basisFun ℝ _ a, Pi.basisFun ℝ _ b]) :
    Descent.SquareTest F U V b t := by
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
  filter_upwards [ht j] with y hy
  let u := U.normalized R j
  let w := u.realWeight y • γ.val.val u.target y
  refine (mean_projects (dimension_succ hr) V D β.val (q := 2 * i) (by omega)
    (by rw [dimension_succ hr]; omega) j y hy.1 w hy.2 (α.val.val u.target y)).trans ?_
  unfold w
  rw [map_smul, _root_.smul_apply, ContinuousAlternatingMap.smul_apply]
  rfl

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
