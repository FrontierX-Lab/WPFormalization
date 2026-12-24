import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedPointEquivalence

/-! Match active slice parameters with actual isomorphisms of the target curve. -/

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



namespace Blocks
variable {u : Cutoff Q} {v : Cutoff P} (A : Blocks F h u v)

variable {x : RealModel d} {y : RealModel e}
    (hx : v.realWeight x ≠ 0) (hy : u.realWeight y ≠ 0)
    (a : P.curve (F.onIndex u.target) (complexify d (F.onChart u.target y)) ⟶
      P.curve v.target (complexify d x))

def realizes (t : A.Item × RealModel 1) : Prop :=
  t.2 ∈ A.active x t.1 ∧ A.slice x t.1 t.2 = y ∧
    (P.comparisonOfIso (F.mapsChart u.target (u.inside (u.supportReal hy)))
      (v.inside (v.supportReal hx)) a).Factors (R (F.onIndex u.target) v.target).span
        (A.location t.1 y).2

theorem represents (hs : Function.Surjective (fderiv ℝ (F.onChart u.target) y)) :
    ∃! t, A.realizes hx hy a t := by
  have h₁ : complexify d (F.onChart u.target y) ∈ (P (F.onIndex u.target)).coordinates.domain :=
    F.mapsChart u.target (u.inside (u.supportReal hy))
  have h₂ := v.inside (v.supportReal hx)
  obtain ⟨w,hw,hu⟩ := P.realizes_iso R h₁ h₂ a
  obtain ⟨t,⟨ht,he,hb⟩,hq⟩ := A.identified hy hs (complexify d x,w)
    ⟨v.supportReal hx,hw.1,hw.2.1⟩ hx rfl
  refine ⟨t,⟨ht,he,?_⟩,?_⟩
  · rw [hb]
    exact hw
  rintro s ⟨h₃,h₄,h₅⟩
  refine hq s ⟨h₃,h₄,Prod.ext ?_ (hu _ h₅)⟩
  exact (congrArg (fun z => (A.location s.1 z).1) h₄.symm).trans (A.location_first h₃)

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
