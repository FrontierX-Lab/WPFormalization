import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedLine
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLine

/-! Descent of the pulled logarithmic determinant through the actual comparison germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Collision

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)


theorem ComparisonGerm.det {a : Arrow S} {x : Model e} (G : F.ComparisonGerm R a x)
    (p : DetFrames P) (z : RealModel e) :
    (detReal R p).changeFrame G.arrow (F.chartMap a.i z) =
      detFactor R p (F.onIndex a.i) (F.onIndex a.j)
        (G.arrow.branch.point (F.onChart a.i (complexify e z))) := by
  change detFactor R p (F.onIndex a.i) (F.onIndex a.j)
    (G.arrow.branch.point (complexify d ((complexify d).symm _))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem matches_log (S : Q.Pairs) (p : DetFrames P) :
    (F.realMap R S).Matches (detReal R p) := by
  intro a x
  let G := F.markGerm R a x
  have ht := (complexify e).continuous.continuousAt (x := x.val)
  filter_upwards [ht.eventually (ComparisonGerm.same_point F R x.property G),
    (realDiagram S).overlapOpen a |>.eventually_mem x.property] with z hz hz'
  let G' := F.markGerm R a ⟨z,hz'⟩
  rw [LocalMap.transition_at _ _ a hz']
  change (detReal R p).changeFrame G'.arrow (F.chartMap a.i z) =
    (detReal R p).changeFrame G.arrow (F.chartMap a.i z)
  rw [ComparisonGerm.det F R G p z, ComparisonGerm.det F R G' p z,(hz G').2.2]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
