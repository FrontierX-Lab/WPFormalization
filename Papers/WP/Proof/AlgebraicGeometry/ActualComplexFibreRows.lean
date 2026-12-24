import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreAssemble

/-! A countable product decomposition with the base chart weights prescribed by the atlas. -/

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

def BranchAt (B : Patch e) : Prop :=
  ∀ x ∈ B.dom, 0 < (B.deriv x).det ∧ B.dom ∈ 𝓝 x ∧
    ∃ a : Arrow R, (realDiagram R).source a = F.onIndex u.target ∧
      (realDiagram R).target a = v.target ∧
      F.onChart u.target (B.fn x) ∈ (realDiagram R).overlap a ∧
      (fun y => (realDiagram R).arrow a (F.onChart u.target (B.fn y))) =ᶠ[𝓝 x] projection h

def shareAt (x : RealModel e) : ℝ≥0∞ :=
  ENNReal.ofReal (realMass R (F.onIndex u.target) v (F.onChart u.target x))

def local_rows : Prop :=
  ∀ᵐ x, x ∈ Function.support u.realWeight →
    ∃ W ∈ 𝓝 x, Patch.Represents (BranchAt F h u v) (shareAt F u v) W

theorem row (hl : local_rows F h u v) :
    ∃ b : ℕ → Patch e, (∀ n, BranchAt F h u v (b n)) ∧
      ∀ᵐ x, (∑' n, ((b n).share x : ℝ≥0∞)) =
        (Function.support u.realWeight).indicator (shareAt F u v) x :=
  Patch.assemble _ _ (fun _ hx => False.elim hx) (fun _ hp _ _ => hp)
    (isOpen_ne_fun u.smoothReal.continuous (continuous_const (y := (0 : ℝ))) |>.measurableSet) hl

theorem target_sum (U : FiniteCover P N) (x : RealModel e)
    (hx : x ∈ Function.support u.realWeight) :
    (∑ j, shareAt F u (U.normalized R j) x) = 1 := by
  have h₁ := F.mapsChart u.target (u.inside (u.supportReal hx))
  have h₂ : complexify d (F.onChart u.target x) ∈
      (P (F.onIndex u.target)).coordinates.domain := h₁
  unfold shareAt realMass
  rw [← ENNReal.ofReal_sum_of_nonneg, U.partition R h₂, ENNReal.ofReal_one]
  intro j _
  rw [mass_sheets R _ h₂]
  exact finsum_nonneg fun _ => (U.normalized R j).nonneg _

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
