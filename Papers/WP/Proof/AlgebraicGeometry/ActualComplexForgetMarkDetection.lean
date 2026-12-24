import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshAnalytic

/-! A collision supplies a detecting tangent on the original source chart. -/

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

namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)

local notation "π₀" => (ContinuousLinearMap.proj 0 : Model 1 →L[ℂ] ℂ)

omit [Smooth C.prestable.projection] in
theorem disk_curve_regular : fderiv ℂ (D.a ∘ π₀) 0 ≠ 0 := by
  have h := D.analytic (π₀ 0) (mem_closedBall_self D.disk.pos.le)
  intro he
  have hv := DFunLike.congr_fun he (fun _ => 1)
  rw [fderiv_comp _ h.differentiableAt (π₀).differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv] at hv
  apply D.regular (mem_ball_self D.disk.pos)
  rw [← fderiv_apply_one_eq_deriv]
  exact hv

theorem detects (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Fin n) (hi : D.disk.point 0 = C.prestable.marks i) :
    letI := reduced_piece Q D.i
    ∃ v, ¬ critical (drop hr (Q.family D.i))
      (Jet.point ((F D.i).regular _ (D.lands 0)) v ≫ (F D.i).chart.span.left) := by
  let _ := reduced_piece Q D.i
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  let f := D.a ∘ π₀
  have hf : AnalyticAt ℂ f 0 := (D.analytic (π₀ 0) hz).comp ((π₀).analyticAt 0)
  have hp : F.onChart D.i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart D.i (D.a 0) := by
    have hR : ∀ᶠ z in 𝓝 (0 : Model 1), π₀ z ∈ closedBall (0 : ℂ) D.disk.r :=
      (π₀).continuous.continuousAt.eventually (closedBall_mem_nhds _ D.disk.pos)
    exact hR.mono fun z h => (D.projects _ h).trans (D.projects _ hz).symm
  let u := eqToHom (congrArg (P.curve (F.onIndex D.i)) (D.projects _ hz)) ≫ D.u
  let ha := precompose ((F D.i).regular _ (D.lands 0)) hf
  obtain ⟨v, hv⟩ := F.arc_fresh hr he hY hZ D.i (D.lands 0) u f hf rfl
    (disk_curve_regular D) hp ha i ((D.position _ hz).trans hi)
  refine ⟨fderiv ℂ f 0 v, ?_⟩
  have ht := Jet.push ha ((F D.i).regular _ (D.lands 0)) (𝟙 _) f hf.differentiableAt
    (show f 0 = D.a 0 from rfl) (Eventually.of_forall fun _ => Category.comp_id _) v
  rw [Category.comp_id] at ht
  rwa [← ht]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
