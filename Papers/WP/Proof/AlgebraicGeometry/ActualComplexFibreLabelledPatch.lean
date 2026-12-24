import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetKey

/-! One labelled patch for each branch on a neighbourhood of a regular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



variable (F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P)

theorem patch_for_key {x : RealModel e} (hx : x ∈ (realDiagram S).chart u.target)
    (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) x))
    (a : SheetKey R (F.onIndex u.target) v) (hc : F.onChart u.target x ∈ a.move.source) :
    ∃ B : Patch e, follows F h u v a B ∧
      ∀ᶠ y in 𝓝 x, B.share y = (v.realWeight (a.move (F.onChart u.target y))).toNNReal := by
  rw [SheetKey.move,Arrow.homeo_source] at hc
  let f := F.onChart u.target
  let g := (realDiagram R).arrow a.arrow
  have hsx := ((realDiagram S).chartOpen _).mem_nhds hx
  have hgx := ((realDiagram R).overlapOpen a.arrow).mem_nhds hc
  have hF : ContDiffAt ℝ 1 f x := ((F.smooth _).contDiffAt hsx).of_le (by simp)
  have hG : ContDiffAt ℝ 1 g (f x) :=
    (((realDiagram R).smooth _).contDiffAt hgx).of_le (by simp)
  have hS : Function.Surjective (fderiv ℝ (g ∘ f) x) := by
    rw [fderiv_comp x (hG.differentiableAt one_ne_zero) (hF.differentiableAt one_ne_zero)]
    exact (regular_arrow a.arrow hc).comp hs
  obtain ⟨B,hB,hb'⟩ := regular_patch h (hG.comp x hF) hS
    (hF.continuousAt.preimage_mem_nhds hgx) (fun z => (v.realWeight z).toNNReal)
    (by have := v.smoothReal.continuous; fun_prop)
  refine ⟨B,?_,hb'⟩
  intro y hy
  obtain ⟨hp,hn,he,hh⟩ := hB y hy
  exact ⟨hp,hn,by rwa [SheetKey.move,Arrow.homeo_source],hh⟩

/-- All the lifts of a source point that can have positive target cutoff.
Each comparison point is recorded separately even if the target coordinates coincide. -/
structure Packet where
  I : Type
  finite : Fintype I
  tag : I → SheetKey R (F.onIndex u.target) v
  patch : I → Patch e
  follows : ∀ a, FibrePatch.follows F h u v (tag a) (patch a)

namespace Packet

variable {F h u v} (A : Packet F h u v)

def Valid (x : RealModel e) : Prop :=
  let y := F.onChart u.target x
  (∀ a, y ∈ (A.tag a).move.source) ∧
  Function.Injective (fun a => (A.tag a).value y) ∧
  (∀ b ∈ Fibre R (F.onIndex u.target) v.target (complexify d y) v.support,
    ∃ a, b = (A.tag a).value y) ∧
  (∀ a, (A.patch a).share x = (v.realWeight ((A.tag a).move y)).toNNReal) ∧
  (∑' a, ((A.patch a).share x : ℝ≥0∞)) = shareAt F u v x

end Packet

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
