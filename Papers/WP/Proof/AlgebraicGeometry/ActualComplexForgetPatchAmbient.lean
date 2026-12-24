import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchProduct

/-! Read a moving marked disk in the ambient atlas of the total space. -/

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

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "G" => Arrow.branch (gate D R hx)

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)




def ambient (y : Model e) : Model d × ℂ := ((G).change (F.onChart D.i y),D.b y)

local notation "N" => ambient D R hx

theorem ambient_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (N) (D.a z) = (x,z) := by
  rw [ambient,D.projects _ hz,D.inverse _ hz]
  exact Prod.ext (G).maps_center rfl

theorem ambient_analytic {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticAt ℂ (N) (D.a z) := by
  have hp := D.pair_analytic hz
  have hf : AnalyticAt ℂ (F.onChart D.i) (D.a z) := analyticAt_fst.comp hp
  have hm : F.onChart D.i (D.a z) ∈ (G).change.source := by
    rw [D.projects _ hz]
    exact (G).center
  exact ((G).analytic _ hm |>.comp hf).prod (D.read _ hz)

variable [Smooth (P.curve j x).prestable.projection]

include he hY hZ in
theorem sheet_ambient {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    D.sheet R hx he hY hZ ∘ (N) =ᶠ[𝓝 (D.a z)] id := by
  have hf : AnalyticAt ℂ (F.onChart D.i) (D.a z) := analyticAt_fst.comp (D.pair_analytic hz)
  have hm : F.onChart D.i (D.a z) ∈ (G).change.source := by
    rw [D.projects _ hz]
    exact (G).center
  filter_upwards [hf.continuousAt.eventually ((G).change.open_source.eventually_mem hm),
    D.thicken_left he hY hZ hz] with y hy hy'
  simp only [Function.comp_apply,sheet,ambient,back,(G).change.left_inv hy]
  exact hy'
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
