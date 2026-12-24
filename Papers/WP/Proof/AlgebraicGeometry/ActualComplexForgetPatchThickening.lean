import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchInverse

/-! An analytic thickening which splits the projection near a whole closed disk. -/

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

variable (D : Patch F C)

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth C.prestable.projection]

include he hY hZ

def thicken : Model d × ℂ → Model e :=
  Function.invFunOn D.pair (D.tube he hY hZ).choose

local notation "L" => thicken D he hY hZ

theorem thicken_left {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (L) ∘ D.pair =ᶠ[𝓝 (D.a z)] id := by
  obtain ⟨ho,hs,hi⟩ := (D.tube he hY hZ).choose_spec
  filter_upwards [ho.eventually_mem (hs ⟨z,hz,rfl⟩)] with y hy
  exact hi.leftInvOn_invFunOn hy

theorem thicken_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (L) (D.x,z) = D.a z := by
  rw [← D.pair_at hz]
  exact (D.thicken_left he hY hZ hz).eq_of_nhds

theorem thicken_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticAt ℂ (L) (D.x,z) ∧ D.pair ∘ (L) =ᶠ[𝓝 (D.x,z)] id := by
  obtain ⟨p,hp,hu,ha⟩ := D.pair_inverse he hY hZ hz
  rw [← D.pair_at hz,← hp]
  rw [← hp] at ha
  have ht : Tendsto p.symm (𝓝 (p (D.a z))) (𝓝 (D.a z)) := by
    simpa only [p.left_inv hu] using ha.continuousAt.tendsto
  have hl := D.thicken_left he hY hZ hz
  rw [← hp] at hl
  have hi := p.open_target.eventually_mem (p.map_source hu)
  have h : ⇑p.symm =ᶠ[𝓝 (p (D.a z))] (L) := by
    filter_upwards [hi,ht.eventually hl] with y hy hy'
    rw [Function.comp_apply,p.right_inv hy] at hy'
    exact hy'.symm
  refine ⟨ha.congr h,?_⟩
  filter_upwards [hi,h] with y hy heq
  rw [Function.comp_apply,← heq,p.right_inv hy]
  rfl
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
