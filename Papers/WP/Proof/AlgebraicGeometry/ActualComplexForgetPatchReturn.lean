import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTangent
/-! An inverse arrow brings the moving marked point back to its real sheet. -/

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

namespace Patch

variable {j : Index Y} {x : Model d}

variable (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

local notation "S₀" => sheet D R hx he hY hZ
local notation "H₀" => familyPoint D R hx he hY hZ

variable (E : Patch F (P.curve j x)) [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "N" => cross D E R hx he hY hZ
local notation "S₁" => sheet E R hx he hY hZ

include R hx he hY hZ
local notation "T" => transit D R hx he hY hZ E

theorem return_arrow (B : Q.Pairs) {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.disk.r)
    (h : D.disk.point 0 = E.disk.point t) :
    ∃ a : Arrow B, a.i = E.i ∧ a.j = D.i ∧ E.a t ∈ a.branch.change.source ∧
      a.branch.change ∘ ((S₁) ∘ (T)) =ᶠ[𝓝 (D.a 0)] id := by
  have hd : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  have ho : (0 : ℂ) ∈ D.disk.overlap E.disk := ⟨mem_ball_self D.disk.pos,t,ht,h⟩
  have hb := D.transit_at R hx he hY hZ E ht h
  have ha : AnalyticAt ℂ ((S₁) ∘ (T)) (D.a 0) := by
    apply AnalyticAt.comp _ (D.transit_analytic R hx he hY hZ E ht h)
    rw [hb]
    exact (E.sheet_near R hx he hY hZ (ball_subset_closedBall ht)).1
  have hc : ((S₁) ∘ (T)) (D.a 0) = E.a t := by
    rw [Function.comp_apply,hb,E.sheet_at R hx he hY hZ (ball_subset_closedBall ht)]
  rw [← hc]
  refine arrow_germ_total B ha analyticAt_id (hc.symm ▸ E.lands t) (D.lands 0) ?_
  have hm := (D.ambient_analytic R hx hd).continuousAt.tendsto
  rw [D.ambient_at R hx hd] at hm
  filter_upwards [hm.eventually (D.agrees_near R hx he hY hZ E ho),D.sheet_ambient R hx he hY hZ hd]
    with y hy hy'
  rw [Function.comp_apply] at hy'
  rw [hy'] at hy
  exact ⟨inv hy.some⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
