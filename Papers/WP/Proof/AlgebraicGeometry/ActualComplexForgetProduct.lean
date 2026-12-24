import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLocalWedge

/-! Change variables in the actual intersection pairing with a germ pullback. -/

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

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}


namespace Aligned

variable (J : Aligned F U V D h) {p q : ℕ}



include J in
theorem push (ho : Oriented D) (hp : p + q = 2 * e) (β : (realDiagram S).forms p)
    (α : (realDiagram R).closedForms q) :
    (∑ i, ∫ z, coefficient S V hp ((realDiagram S).wedge β (F.closed q α).val) i z) =
      ∑ j, ∫ x, ∑ i, ∫ y, localDensity h V D hp β i j (x,y)
        (α.val.val (U.normalized R j).target x) ∂parameterMeasure := by
  let b := (realDiagram S).wedge β (F.closed q α).val
  have hs (i : Fin M) (z : RealModel e) (hz : z ∉ (D.slices h).region i) :
      coefficient S V hp b i z = 0 := by
    have hu : (V.normalized S i).realWeight z = 0 := by
      by_contra hh
      exact hz (J.covers i hh)
    rw [coefficient, hu, zero_mul]
  rw [(D.slices h).sum_push (coefficient S V hp b) (coefficient_integrable S V hp b) hs]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (Eventually.of_forall fun y => J.pulled ho hp β α i j (x,y))

variable [∀ j, LocallyOfFiniteType (Z j).ground]

include J in
theorem projected (ho : Oriented D) (hp : p + q = e)
    (β : (realDiagram S).closedForms (2 * p)) (α : (realDiagram R).closedForms (2 * q)) :
    (realDiagram S).integrateEven e (V.pair S)
        (incForm S p β * F.pull (incForm R q α)) =
    ∑ j, ∫ x, ∑ i, ∫ y, localDensity h V D
      ((Nat.mul_add 2 p q).symm.trans (congrArg (2 * ·) hp)) β.val i j (x,y)
      (α.val.val (U.normalized R j).target x) ∂parameterMeasure := by
  have he : F.pull (incForm R q α) = incForm S q (F.closed (2 * q) α) := by
    unfold incForm
    rw [F.pull_of, F.quotient_mk]
  rw [he, product_integral S V hp]
  exact J.push ho _ β.val α

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
