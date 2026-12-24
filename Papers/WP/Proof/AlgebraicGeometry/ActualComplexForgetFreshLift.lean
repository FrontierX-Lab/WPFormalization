import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshArc
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalarZero

/-! Lift the forgetful arc through an affine open of the fixed fibre. -/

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

set_option maxHeartbeats 1400000 in
-- Lift to the closed fibre and then through its actual affine open neighbourhood.
theorem lift :
    ∃ c : Model 1 → Point (aff H.R), AnalyticPoints c 0 ∧
      (∀ᶠ z in 𝓝 0, c z ≫ H.m = (F D.i).point (D.a (π₀ z))) ∧
      (∀ᶠ z in 𝓝 0, complexPointEval (c z) H.δ = D.scalar r (π₀ z)) := by
  let B := (P (F.onIndex D.i)).coordinates
  let j := B.point D.x
  let L := (F D.i).chart.span
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) D.disk.pos.le
  have h₁ := F.mapsChart D.i (D.lands 0)
  rw [D.projects 0 h₀] at h₁
  let _ : IsAffine (P.family (F.onIndex D.i)).base := (P (F.onIndex D.i)).affine
  let _ : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id
    (P.family (F.onIndex D.i)).ground j (B.ground_eq h₁)
  let f := D.a ∘ π₀
  have hf : AnalyticAt ℂ f 0 := (D.analytic (π₀ 0) h₀).comp ((π₀).analyticAt 0)
  let a := (F D.i).point ∘ f
  have ha : AnalyticPoints a 0 := precompose ((F D.i).regular _ (D.lands _)) hf
  have hR : ∀ᶠ z in 𝓝 (0 : Model 1), π₀ z ∈ closedBall (0 : ℂ) D.disk.r :=
    (π₀).continuous.continuousAt.eventually (closedBall_mem_nhds _ D.disk.pos)
  have hj : ∀ᶠ z in 𝓝 0, a z ≫ L.right = j := by
    filter_upwards [hR] with z hz
    exact ((F D.i).right _ (D.lands _)).trans (congrArg B.point (D.projects _ hz))
  let t := pullback.fst L.right j
  let u := pullback.lift H.m H.b H.hm
  obtain ⟨d,hd,he⟩ := Position.closed_lift t ha (by
    filter_upwards [hj] with z hz
    exact ⟨pullback.lift (a z) (𝟙 _) (hz.trans (Category.id_comp j).symm),
      pullback.lift_fst _ _ _⟩)
  have hy : H.y ≫ u = d 0 := by
    apply (cancel_mono t).mp
    rw [Category.assoc,show u ≫ t = H.m from pullback.lift_fst _ _ _,H.hy,he.self_of_nhds]
    rfl
  obtain ⟨c,hc⟩ := affine_lift u hd hy
  have hm : ∀ᶠ z in 𝓝 0, c z ≫ H.m = a z := by
    filter_upwards [hc.projects,he] with z hz hz'
    rw [← show u ≫ t = H.m from pullback.lift_fst _ _ _,← Category.assoc,hz,hz']
  refine ⟨c,hc.analytic,hm,?_⟩
  filter_upwards [hm,hj,hR] with z hz hz' h
  apply H.hscalar _ _ h hz
  apply (cancel_mono j).mp
  rw [Category.assoc,← show H.m ≫ L.right = H.b ≫ j from H.hm,
    ← Category.assoc,hz,hz',Category.id_comp]

end Presentation

end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
