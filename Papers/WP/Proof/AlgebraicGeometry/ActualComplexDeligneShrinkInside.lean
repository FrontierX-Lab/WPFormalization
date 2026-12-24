import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCutNorm

/-! Shrink an isolating patch to meet a prescribed neighbourhood condition. -/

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


variable {M : Set (Point C.prestable.curve)}

theorem Patch.shrink_inside (D : Patch F C)
    (hi : ∀ t ∈ closedBall (0 : ℂ) D.disk.r, D.disk.point t ∈ M → t = 0)
    (u : Index Z → Model e → Prop) (hu : ∀ᶠ y in 𝓝 (D.a 0), u D.i y) :
    ∃ B : Patch F C, B.disk.point 0 = D.disk.point 0 ∧
      (∀ t ∈ closedBall (0 : ℂ) B.disk.r, B.disk.point t ∈ M → t = 0) ∧
      ∀ t ∈ closedBall (0 : ℂ) B.disk.r, u B.i (B.a t) := by
  have he := (D.smooth.continuous.tendsto 0).eventually hu
  have hs : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ closedBall 0 D.disk.r := closedBall_mem_nhds _ D.disk.pos
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hs.and he)
  let B : Disk C.prestable.projection := {D.disk with
    r := r, pos := hr, inside := fun t ht => D.disk.inside t (h ht).1}
  refine ⟨{
    disk := B, i := D.i, x := D.x, u := D.u, a := D.a, b := D.b
    smooth := D.smooth, lands := D.lands
    analytic := fun t ht => D.analytic t (h ht).1
    inverse := fun t ht => D.inverse t (h ht).1
    projects := fun t ht => D.projects t (h ht).1
    position := fun t ht => D.position t (h ht).1
    isolated := fun t ht => D.isolated t (h ht).1
    read := fun t ht => D.read t (h ht).1
    covers := fun t ht => D.covers t (h ht).1 }, rfl, ?_⟩
  exact ⟨fun t ht => hi t (h ht).1,fun _ ht => (h ht).2⟩

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
