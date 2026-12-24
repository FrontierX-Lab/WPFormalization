import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceIso

/-! The inverse correspondence includes all marked automorphisms of a fixed target. -/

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
    {i : A.Item} {w : RealModel 1}

theorem positive_source (hw : w ∈ A.active x i) : u.realWeight (A.slice x i w) ≠ 0 :=
  A.inside i.1 (A.in_cell i hw.2)

theorem positive_target (hw : w ∈ A.active x i) : v.realWeight x ≠ 0 := by
  have ht := A.weight i hw.1 hw.2
  rw [projection_coordinates] at ht
  exact ht.symm ▸ (show ((A.part i).share (A.slice x i w) : ℝ) ≠ 0 from
    NNReal.coe_ne_zero.mpr hw.2)

theorem unique_iso (hw : w ∈ A.active x i) :
    ∃! a, A.realizes (A.positive_target hw) (A.positive_source hw) a (i,w) := by
  have hy := A.positive_source hw
  have hx := A.positive_target hw
  have h₁ : complexify d (F.onChart u.target (A.slice x i w)) ∈
      (P (F.onIndex u.target)).coordinates.domain := F.mapsChart _ (u.inside (u.supportReal hy))
  have h₂ : complexify d x ∈ (P v.target).coordinates.domain := v.inside (v.supportReal hx)
  have hb := A.location_mem i hw.2
  have ht := hb.2.2
  rw [A.location_first hw] at ht
  obtain ⟨a,ha⟩ := Pieces.exists_iso_of_point h₁ h₂ hb.2.1 ht
  exact ⟨a,⟨hw,rfl,ha⟩,fun _ h => Pieces.unique_iso_of_point h₁ h₂ h.2.2 ha⟩

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
