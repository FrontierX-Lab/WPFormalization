import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshLift

/-! A collision gives a simple zero of the canonical comparison on every regular disk. -/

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
    [Smooth C.prestable.projection] (D : Patch F C) (r : C.prestable.curve)
    (H : D.Presentation r)

namespace Presentation

local notation "π₀" => (ContinuousLinearMap.proj 0 : Model 1 →L[ℂ] ℂ)

private theorem zero_at (t : Fin n) (h : D.disk.point 0 = C.prestable.marks t) :
    D.scalar r 0 = 0 := by
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  unfold scalar
  split
  · dsimp only
    split
    · exact Vertical.zero _ _ _ _ t ((D.position 0 hz).trans h)
    rfl
  rfl

private theorem first (f : ℂ → ℂ) (hf : AnalyticAt ℂ (f ∘ π₀) 0) :
    AnalyticAt ℂ f 0 := by
  let j : ℂ →L[ℂ] Model 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  have hf' : AnalyticAt ℂ (f ∘ π₀) (j 0) := hf
  exact hf'.comp (j.analyticAt 0)

omit [Smooth C.prestable.projection] in
private theorem regular : fderiv ℂ (D.a ∘ π₀) 0 ≠ 0 := by
  have h := D.analytic (π₀ 0) (mem_closedBall_self D.disk.pos.le)
  intro he
  have hv := DFunLike.congr_fun he (fun _ => 1)
  rw [fderiv_comp _ h.differentiableAt (π₀).differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv] at hv
  apply D.regular (mem_ball_self D.disk.pos)
  rw [← fderiv_apply_one_eq_deriv]
  exact hv

include H in
theorem analytic_deriv (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z) :
    AnalyticAt ℂ (D.scalar r) 0 ∧
      ∀ t, D.disk.point 0 = C.prestable.marks t → deriv (D.scalar r) 0 ≠ 0 := by
  obtain ⟨c,hc,hm,hδ⟩ := lift D r H
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  have hh : AnalyticAt ℂ (D.scalar r) 0 :=
    first _ ((hc.self_of_nhds H.δ).congr hδ)
  refine ⟨hh,?_⟩
  intro t ht hzero
  let f := D.a ∘ π₀
  have hf : AnalyticAt ℂ f 0 := (D.analytic (π₀ 0) hz).comp ((π₀).analyticAt 0)
  have hp : F.onChart D.i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart D.i (D.a 0) := by
    have hR : ∀ᶠ z in 𝓝 (0 : Model 1), π₀ z ∈ closedBall (0 : ℂ) D.disk.r :=
      (π₀).continuous.continuousAt.eventually (closedBall_mem_nhds _ D.disk.pos)
    exact hR.mono fun z h => (D.projects _ h).trans (D.projects _ hz).symm
  let u := eqToHom (congrArg (P.curve (F.onIndex D.i)) (D.projects _ hz)) ≫ D.u
  let ha := precompose ((F D.i).regular _ (D.lands 0)) hf
  let _ := reduced_piece Q D.i
  obtain ⟨v,hv⟩ := F.arc_fresh hr he hY hZ D.i (D.lands 0) u f hf rfl (regular D) hp ha t
    ((D.position _ hz).trans ht)
  have hn : (Jet.point hc v).appTop H.δ ≠ 0 := by
    intro h
    have hn := (H.hδ (Jet.point hc v)).mp h
    rw [← Category.assoc,Jet.point_comp hc ha H.m hm v] at hn
    exact hv hn
  apply Jet.read_ne _ _ hn
  rw [Jet.point_value]
  have hE : (fun z => complexPointEval (c z) H.δ) =ᶠ[𝓝 0] (D.scalar r ∘ π₀) := hδ
  refine TrivSqZeroExt.ext (hδ.self_of_nhds.trans (zero_at D r t ht)) ?_
  have hh₀ : AnalyticAt ℂ (D.scalar r) (π₀ 0) := hh
  change fderiv ℂ (fun z => complexPointEval (c z) H.δ) 0 v = 0
  rw [hE.fderiv_eq (𝕜 := ℂ),fderiv_comp _ hh₀.differentiableAt (π₀).differentiableAt,
    ContinuousLinearMap.comp_apply]
  have hh' := (hh.differentiableAt.hasDerivAt.hasFDerivAt).fderiv
  rw [map_zero,hh',hzero]
  simp

end Presentation

end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
