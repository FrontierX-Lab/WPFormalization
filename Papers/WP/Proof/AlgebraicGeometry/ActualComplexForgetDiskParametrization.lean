import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskArrow

/-! Compatibility of actual marked-curve parametrizations across all disk overlaps. -/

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

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable (S : System F C) (i j : Fin S.size)

open Pieces.Moving.FibreIntegral.Plane

variable [Smooth C.prestable.projection] (R : Q.Pairs)

theorem same_curve {z t : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) (ht : t ∈ closedBall (0 : ℂ) (S.disk j).r)
    (he : (S.disk i).point z = (S.disk j).point t) :
    Nonempty (Q.curve (S.patch i).i ((S.patch i).a z) ⟶
      Q.curve (S.patch j).i ((S.patch j).a t)) := by
  let A := S.patch i
  let B := S.patch j
  let u := eqToHom (congrArg (P.curve (F.onIndex A.i)) (A.projects z hz)) ≫ A.u
  let v := eqToHom (congrArg (P.curve (F.onIndex B.i)) (B.projects t ht)) ≫ B.u
  obtain ⟨a,_,_⟩ := (F.fixed_iff _ _ (A.lands z) (B.lands t) u v).mp
    ((A.position z hz).trans (he.trans (B.position t ht).symm))
  exact ⟨a⟩

omit [Smooth C.prestable.projection] in
theorem changes {z : ℂ} (hz : z ∈ (S.cover.change i j).source) :
    z ∈ ball (0 : ℂ) (S.disk i).r ∧
    S.cover.change i j z ∈ ball (0 : ℂ) (S.disk j).r ∧
    (S.disk i).point z = (S.disk j).point (S.cover.change i j z) := by
  change z ∈ (S.disk i).small.overlap (S.disk j).small at hz
  obtain ⟨ht,he⟩ := (S.disk i).small.moves (S.disk j).small hz
  exact ⟨ball_subset_ball (S.disk i).small_lt.le hz.1,
    ball_subset_ball (S.disk j).small_lt.le ht,he⟩

theorem compatible {z : ℂ} (hz : z ∈ (S.cover.change i j).source) :
    ∃ a : Arrow R, a.i = (S.patch i).i ∧ a.j = (S.patch j).i ∧
      (S.patch i).a z ∈ a.branch.change.source ∧
      a.branch.change ∘ (S.patch i).a =ᶠ[𝓝 z] (S.patch j).a ∘ S.cover.change i j := by
  obtain ⟨h₁,h₂,_⟩ := S.changes i j hz
  have ht : AnalyticAt ℂ (S.cover.change i j) z :=
    (S.disk i).small.transfer_analytic (S.disk j).small hz
  apply arrow_germ R ((S.patch i).analytic _ (ball_subset_closedBall h₁))
    (((S.patch j).analytic _ (ball_subset_closedBall h₂)).comp ht)
    ((S.patch i).lands _) ((S.patch j).lands _)
  filter_upwards [(S.cover.change i j).open_source.eventually_mem hz] with t h
  obtain ⟨ha,hb,he⟩ := S.changes i j h
  exact S.same_curve i j (ball_subset_closedBall ha) (ball_subset_closedBall hb) he

def charts : Parametrization S.cover (realDiagram R) where
  index i := (S.patch i).i
  param i := (complexify e).symm ∘ (S.patch i).a
  smooth i := (complexify e).symm.contDiff.comp (S.patch i).smooth
  lands i z := by
    change complexify e ((complexify e).symm ((S.patch i).a z)) ∈
      (Q (S.patch i).i).coordinates.domain
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (S.patch i).lands _
  compatible i j z hz := by
    obtain ⟨a,ha,hb,hm,he⟩ := S.compatible i j R hz
    refine ⟨a,ha,hb,?_,?_⟩
    · change complexify e ((complexify e).symm ((S.patch i).a z)) ∈ a.branch.change.source
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hm
    filter_upwards [he] with t ht
    change (complexify e).symm (a.branch.change (complexify e
      ((complexify e).symm ((S.patch i).a t)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (complexify e).symm ht

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
