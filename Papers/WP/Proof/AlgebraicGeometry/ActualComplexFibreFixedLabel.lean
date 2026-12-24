import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceTarget

/-! Both the projected chart value and the target identification are fixed on each slice. -/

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

variable {x : RealModel d} {i : A.Item} {w z : RealModel 1}

theorem constant_base (hw : w ∈ A.active x i) :
    ∀ᶠ t in 𝓝 w, F.onChart u.target (A.slice x i t) = F.onChart u.target (A.slice x i w) := by
  have hs := (A.labelled i _ hw.1).2.2.1
  filter_upwards [(coordinates_deriv h x w).continuousAt.eventually
    (eventually_mem_set.mpr (A.labelled i _ hw.1).2.1), A.local_projection hw] with t ht hv
  exact (A.key i).move.injOn (A.labelled i _ ht).2.2.1 hs (hv.trans (A.at_target hw).symm)

theorem equal_base (hw : w ∈ A.active x i) (hz : z ∈ A.active x i) :
    F.onChart u.target (A.slice x i z) = F.onChart u.target (A.slice x i w) :=
  (A.key i).move.injOn (A.labelled i _ hz.1).2.2.1 (A.labelled i _ hw.1).2.2.1
    ((A.at_target hz).trans (A.at_target hw).symm)

theorem same_label {v₁ v₂ : RealModel d} (he : v₁ = v₂)
    (h₁ : complexify _ v₁ ∈ (P (F.onIndex u.target)).coordinates.domain)
    (h₂ : complexify _ v₂ ∈ (P (F.onIndex u.target)).coordinates.domain)
    (ht : complexify _ x ∈ (P v.target).coordinates.domain)
    {a : P.curve (F.onIndex u.target) (complexify _ v₁) ⟶ P.curve v.target (complexify _ x)}
    {b : P.curve (F.onIndex u.target) (complexify _ v₂) ⟶ P.curve v.target (complexify _ x)}
    (ha : (P.comparisonOfIso h₁ ht a).Factors
      (R (F.onIndex u.target) v.target).span ((A.key i).value v₁).2)
    (hb : (P.comparisonOfIso h₂ ht b).Factors
      (R (F.onIndex u.target) v.target).span ((A.key i).value v₂).2) : HEq a b := by
  subst v₂
  exact heq_of_eq (Pieces.unique_iso_of_point h₁ ht ha hb)

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
