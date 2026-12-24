import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisintegration
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRegularPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionReal

/-! Oriented inverse coordinates for a single sheet of the target atlas. -/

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


theorem regular_arrow (a : Arrow R) {x : RealModel d}
    (hx : x ∈ (realDiagram R).overlap a) :
    Function.Surjective (fderiv ℝ ((realDiagram R).arrow a) x) := by
  let p := a.branch.change
  have hs : complexify d x ∈ p.source := hx
  exact Submersion.full_rank (a.branch.analytic _ hs) (a.branch.analytic_inv _ (p.map_source hs))
    (p.left_inv hs) ((p.open_target.eventually_mem (p.map_source hs)).mono
      fun _ hy => p.right_inv hy)

variable (F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P)

theorem regular_sheet {x : RealModel e} (hx : x ∈ (realDiagram S).chart u.target)
    (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) x)) (a : Arrow R)
    (ha : (realDiagram R).source a = F.onIndex u.target)
    (hb : (realDiagram R).target a = v.target)
    (hc : F.onChart u.target x ∈ (realDiagram R).overlap a) :
    ∃ B : Patch e, BranchAt F h u v B ∧ ∀ᶠ y in 𝓝 x,
      B.share y = (v.realWeight ((realDiagram R).arrow a (F.onChart u.target y))).toNNReal := by
  let f := F.onChart u.target
  let g := (realDiagram R).arrow a
  have hsx := ((realDiagram S).chartOpen _).mem_nhds hx
  have hgx := ((realDiagram R).overlapOpen a).mem_nhds hc
  have hF : ContDiffAt ℝ 1 f x := ((F.smooth _).contDiffAt hsx).of_le (by simp)
  have hG : ContDiffAt ℝ 1 g (f x) :=
    (((realDiagram R).smooth _).contDiffAt hgx).of_le (by simp)
  have hS : Function.Surjective (fderiv ℝ (g ∘ f) x) := by
    rw [fderiv_comp x (hG.differentiableAt one_ne_zero) (hF.differentiableAt one_ne_zero)]
    exact (regular_arrow a hc).comp hs
  obtain ⟨B,hB,hb'⟩ := regular_patch h (hG.comp x hF) hS
    (hF.continuousAt.preimage_mem_nhds hgx) (fun z => (v.realWeight z).toNNReal)
    (by have := v.smoothReal.continuous; fun_prop)
  refine ⟨B,?_,hb'⟩
  intro y hy
  obtain ⟨hp,hn,he,hh⟩ := hB y hy
  exact ⟨hp,hn,a,ha,hb,he,hh⟩
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
