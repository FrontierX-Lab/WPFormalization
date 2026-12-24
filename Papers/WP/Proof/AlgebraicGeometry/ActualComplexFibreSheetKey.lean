import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisintegrationRegular

/-! Retain the comparison point of each local branch in the disintegration. -/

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



structure SheetKey (R : P.Pairs) (i : Index Y) (v : Cutoff P) where
  center : Model d
  inside : center ∈ (P i).coordinates.domain
  branch : Branches R i v center

namespace SheetKey

variable {i : Index Y} {v : Cutoff P} (a : SheetKey R i v)

def arrow : Arrow R := branchArrow R i v a.inside a.branch

def move := a.arrow.homeo

def value (z : RealModel d) : Values R i v.target :=
  branchValue R i v a.inside a.branch (complexify d z)

theorem first (z : RealModel d) : (a.value z).1 = complexify d (a.move z) := by
  exact ((complexify d).apply_symm_apply _).symm

theorem belongs {z : RealModel d} (hz : z ∈ a.move.source)
    (hw : v.realWeight (a.move z) ≠ 0) :
    a.value z ∈ Fibre R i v.target (complexify d z) v.support := by
  rw [move,Arrow.homeo_source] at hz
  refine ⟨?_,a.arrow.branch.left _ ?_,?_⟩
  · rw [a.first]
    exact v.supportReal hw
  · exact hz
  · exact a.arrow.branch.right _ hz

end SheetKey

variable (F) (h : e = d + 1) (u : Cutoff Q) (v : Cutoff P)

def follows (a : SheetKey R (F.onIndex u.target) v) (B : Patch e) : Prop :=
  ∀ z ∈ B.dom, 0 < (B.deriv z).det ∧ B.dom ∈ 𝓝 z ∧
    F.onChart u.target (B.fn z) ∈ a.move.source ∧
    (fun y => a.move (F.onChart u.target (B.fn y))) =ᶠ[𝓝 z] projection h

theorem follows.branch {a : SheetKey R (F.onIndex u.target) v} {B : Patch e}
    (ha : follows F h u v a B) : BranchAt F h u v B := by
  intro z hz
  obtain ⟨hp,hn,hs,he⟩ := ha z hz
  rw [SheetKey.move,Arrow.homeo_source] at hs
  exact ⟨hp,hn,a.arrow,rfl,rfl,hs,he⟩

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
