import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreSystem

/-! Analytic change of coordinate between actual open subschemes of the old curve. -/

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

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D E : Disk p) {x y : ℂ}

def coord (x : ℂ) : Model 1 := fun _ => D.c + x

theorem coord_analytic : AnalyticAt ℂ D.coord x := by
  have h : AnalyticAt ℂ (fun z => D.c + z) x := analyticAt_const.add analyticAt_id
  exact (Position.axis.symm.analyticAt _).comp h

theorem transition (hx : x ∈ ball (0 : ℂ) D.r) (hy : y ∈ ball (0 : ℂ) E.r)
    (he : D.point x = E.point y) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = y ∧
      ∀ᶠ z in 𝓝 x, f z ∈ ball (0 : ℂ) E.r ∧ D.point z = E.point (f z) := by
  have hx' := D.inside _ (ball_subset_closedBall hx)
  have hy' := E.inside _ (ball_subset_closedBall hy)
  have h₁ : D.A.point (D.coord x) ≫ D.j = E.localPoint y ≫ E.j ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact he
  obtain ⟨V,hV,l,r,b,hl,hb,hb'⟩ := Position.immersed_lift D.j (𝟙 _) E.j
    (D.A.analytic _ hx') (Eventually.of_forall fun z => ⟨_,(Category.comp_id _).symm⟩)
    (E.localPoint y) h₁
  rw [Category.comp_id] at hl
  let a := fun z => b z ≫ r
  have ha : AnalyticPoints a (D.coord x) := hb.comp r
  have hu : ∀ᶠ z in 𝓝 (D.coord x), D.A.point z ≫ D.j = a z ≫ E.j := by
    filter_upwards [hb'] with z hz
    rw [← hz,Category.assoc,hl,← Category.assoc]
  have h₀ : a (D.coord x) = E.localPoint y := (cancel_mono E.j).mp
    (hu.self_of_nhds.symm.trans he)
  have hg : ∀ᶠ z in 𝓝 (D.coord x), a z ≫ E.j ≫ p = 𝟙 _ := by
    filter_upwards [hu,D.A.isOpen.eventually_mem hx'] with z hz hz'
    rw [← Category.assoc,← hz,Category.assoc,D.A.ground_eq hz']
  have h := E.A.recovers ha hg hy' h₀
  let f := fun z => Position.axis (E.A.read (a (D.coord z))) - E.c
  have hf : AnalyticAt ℂ f x :=
    ((Position.axis.analyticAt _).comp ((E.A.read_analytic ha).comp D.coord_analytic)).sub
      analyticAt_const
  have hf₀ : f x = y := by
    change Position.axis (E.A.read (a (D.coord x))) - E.c = _
    rw [h₀,localPoint,E.A.read_point hy']
    exact add_sub_cancel_left _ _
  have ht : Tendsto f (𝓝 x) (𝓝 y) := hf₀ ▸ hf.continuousAt
  refine ⟨f,hf,hf₀,?_⟩
  filter_upwards [ht.eventually (isOpen_ball.eventually_mem hy),
    D.coord_analytic.continuousAt.eventually (hu.and h)] with z hz hz'
  have e : E.coord (f z) = E.A.read (a (D.coord z)) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact add_sub_cancel _ _
  exact ⟨hz,hz'.1.trans (congrArg (· ≫ E.j) (hz'.2.2.trans (congrArg E.A.point e.symm)))⟩

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
