import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailExclude
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiSmooth

/-! Vertical tangency to a smooth hypersurface whose image avoids a dense open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {d e : ℕ} {f : Model e → Model d} {r : Model e → ℂ} {x : Model e}

theorem rank_near_pair (he : e = d + 1) (hf : AnalyticAt ℂ f x) (hr : AnalyticAt ℂ r x)
    (hF : Function.Surjective (fderiv ℂ f x))
    (v : Model e) (hv : fderiv ℂ f x v = 0) (hw : fderiv ℂ r x v ≠ 0) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (fderiv ℂ f y) := by
  obtain ⟨p,hp,hx,ha⟩ := Transverse.pair_inverse he hf hr hF v hv hw
  have ha' : AnalyticAt ℂ p.symm (p x) := by rw [hp]; exact ha
  filter_upwards [p.open_source.eventually_mem hx,hf.eventually_analyticAt,
    (p.continuousAt hx).eventually ha'.eventually_analyticAt] with y hy hf' hq
  have ha₀ : f ∘ p.symm =ᶠ[𝓝 (p y)] ⇑(ContinuousLinearMap.fst ℂ (Model d) ℂ) := by
    filter_upwards [p.open_target.eventually_mem (p.map_source hy)] with w hw'
    have hz := congrArg Prod.fst (p.right_inv hw')
    rw [hp] at hz
    exact hz
  have hd := ha₀.fderiv_eq (𝕜 := ℂ)
  have h₁ : DifferentiableAt ℂ f (p.symm (p y)) := by rw [p.left_inv hy]; exact hf'.differentiableAt
  rw [fderiv_comp _ h₁ hq.differentiableAt,p.left_inv hy,
    (ContinuousLinearMap.fst ℂ (Model d) ℂ).hasFDerivAt.fderiv] at hd
  exact fun w => ⟨fderiv ℂ p.symm (p y) (w,0),DFunLike.congr_fun hd (w,0)⟩

theorem vertical_tangent (he : e = d + 1) (hf : AnalyticAt ℂ f x) (hr : AnalyticAt ℂ r x)
    (hz : r x = 0) (hF : Function.Surjective (fderiv ℂ f x))
    {P : Model d → Prop} (hs : ∃ᶠ y in 𝓝 (f x), P y)
    (hn : ∀ᶠ z in 𝓝 x, r z = 0 → ¬ P (f z)) (v : Model e) (hv : fderiv ℂ f x v = 0) :
    fderiv ℂ r x v = 0 := by
  by_contra hw
  obtain ⟨p,hp,hx,_⟩ := Transverse.pair_inverse he hf hr hF v hv hw
  have he' : p x = (f x,0) := by simp [hp,hz]
  have hc : Tendsto (fun y => (y,(0 : ℂ))) (𝓝 (f x)) (𝓝 (p x)) := by
    rw [he']
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  have hc' : Tendsto p.symm (𝓝 (p x)) (𝓝 x) := by
    have h := (p.symm.continuousAt (p.map_source hx)).tendsto
    rwa [p.left_inv hx] at h
  apply hs
  filter_upwards [(hc'.comp hc).eventually hn,
    hc.eventually (p.open_target.eventually_mem (p.map_source hx))] with y hy ht
  have hr' := p.right_inv ht
  rw [hp] at hr'
  have h := hy (congrArg Prod.snd hr')
  have heq : f (p.symm (y,0)) = y := congrArg Prod.fst hr'
  rw [← heq]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
