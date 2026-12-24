import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLine
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoinedUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealMap

/-! The local comparison germs have consistent marked transitions on the original overlaps. -/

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

theorem ComparisonGerm.same_point {a : Arrow S} {x : Model e} (hx : x ∈ (diagram S).overlap a)
    (G : F.ComparisonGerm R a x) :
    ∀ᶠ z in 𝓝 x, ∀ G' : F.ComparisonGerm R a z,
      z ∈ (diagram S).overlap a ∧ F.onChart a.i z ∈ (diagram R).overlap G.arrow ∧
      G.arrow.branch.point (F.onChart a.i z) =
        G'.arrow.branch.point (F.onChart a.i z) := by
  filter_upwards [a.branch.change.open_source.eventually_mem hx,G.commutes hx,
    G.route.first,G.route.second,G.route.third] with z hz hu hf hs ht
  intro G'
  refine ⟨hz,hu.1,hu.2.1.trans (Eq.trans ?_ G'.arrow.branch.at_center.symm)⟩
  exact Joined.unique (F.pair R a).universal G.factors G'.factors (G.route.path z)
    (G'.route.path z) (hf.trans G'.route.first.self_of_nhds.symm)
      (hs.trans G'.route.second.self_of_nhds.symm) (ht.trans G'.route.third.self_of_nhds.symm)

variable [∀ i, LocallyOfFiniteType (Y i).ground]

theorem ComparisonGerm.frame {a : Arrow S} {x : Model e} (G : F.ComparisonGerm R a x)
    (p : Fin n) {z : RealModel e} (hz : F.onChart a.i (complexify e z) ∈
      (diagram R).overlap G.arrow) :
    (markedLine R p).changeFrame G.arrow (F.chartMap a.i z) =
      complexPointEval (G.arrow.branch.point (F.onChart a.i (complexify e z)))
        (markedCotangentTransition (F.pair R a).span.onCartesianFamilies p
          ((P (F.onIndex a.i)).frames p) ((P (F.onIndex a.j)).frames p)).val := by
  have h : F.chartMap a.i z ∈ (realDiagram R).overlap G.arrow := by
    change complexify d ((complexify d).symm _) ∈ G.arrow.branch.change.source
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  rw [markedLine, MarkedComplexCharts.changeFrame_eq _ _ _ _ h]
  change complexPointEval (G.arrow.branch.point (complexify d ((complexify d).symm _))) _ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 1600000 in
-- The right-hand frame is evaluated over the actual projected comparison point.
theorem matches_line (S : Q.Pairs) (p : Fin n) :
    (F.realMap R S).Matches (markedLine R p) := by
  intro a x
  let G := F.markGerm R a x
  have ht := (complexify e).continuous.continuousAt (x := x.val)
  filter_upwards [ht.eventually (ComparisonGerm.same_point F R x.property G),
    (realDiagram S).overlapOpen a |>.eventually_mem x.property] with z hz hz'
  let G' := F.markGerm R a ⟨z,hz'⟩
  rw [LocalMap.transition_at _ _ a hz']
  change (markedLine R p).changeFrame G'.arrow (F.chartMap a.i z) =
    (markedLine R p).changeFrame G.arrow (F.chartMap a.i z)
  rw [ComparisonGerm.frame F R G p (hz G').2.1,
    ComparisonGerm.frame F R G' p (show F.onChart a.i (complexify e z) ∈
      (diagram R).overlap G'.arrow from G'.arrow.branch.center),(hz G').2.2]
  rfl

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
