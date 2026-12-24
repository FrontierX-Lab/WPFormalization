import Papers.WP.Proof.Local.OriginalSignedTurns
import Papers.WP.Proof.Local.RecordedChildPublished
import Papers.WP.Proof.Local.MarkedPathLimit
import Batteries.Tactic.OpenPrivate

/-! Close a label path at the seam and evaluate it continuously at a variable cyclic phase. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape

open private relativeContourTime_phase_eq from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPhases

def loopRead (f : C(I, ℝ)) (s : I) : ℝ := f s - (s : ℝ) * (f 1 - f 0)

theorem loopRead_seam (f : C(I, ℝ)) : loopRead f 1 = loopRead f 0 := by
  simp [loopRead]

theorem loopRead_phase (f : C(I, ℝ)) {s t : I}
    (h : Int.fract (s : ℝ) = Int.fract (t : ℝ)) : loopRead f s = loopRead f t := by
  rcases relativeContourTime_phase_eq h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (loopRead_seam f).symm
  · exact loopRead_seam f

def turnRead (r : I) (f : C(I, ℝ)) (s : I) : ℝ :=
  loopRead f (finiteContourRotate r s) - loopRead f r

theorem continuous_turnRead :
    Continuous (fun z : (I × C(I, ℝ)) × I => turnRead z.1.1 z.1.2 z.2) := by
  let X := (I × C(I, ℝ)) × I
  let a (z : X) := (z.1.1 : ℝ) + (z.2 : ℝ)
  let b (t : ℝ) : I := projIcc 0 1 zero_le_one t
  let A := {z : X | a z ≤ 1}
  let F (z : X) := loopRead z.1.2 (b (a z))
  let G (z : X) := loopRead z.1.2 (b (a z - 1))
  have hb : Continuous b := continuous_projIcc
  have ha : Continuous a := by unfold a X; fun_prop
  have hF : Continuous F := by unfold F loopRead; fun_prop
  have hG : Continuous G := by unfold G loopRead; fun_prop
  have hBoundary (z : X) (hz : z ∈ frontier A) : F z = G z := by
    have h : a z = 1 := frontier_le_subset_eq ha continuous_const hz
    unfold F G
    rw [h,sub_self]
    have h1 : b 1 = 1 := projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
    have h0 : b 0 = 0 := projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
    rw [h1,h0,loopRead_seam]
  have hEval : (fun z : X => loopRead z.1.2 (finiteContourRotate z.1.1 z.2)) =
      A.piecewise F G := by
    funext z
    have h : b (finiteContourRotate z.1.1 z.2) = finiteContourRotate z.1.1 z.2 :=
      projIcc_of_mem zero_le_one (finiteContourRotate z.1.1 z.2).property
    conv_lhs => rw [← h]
    change loopRead z.1.2 (b (if a z ≤ 1 then a z else a z - 1)) = _
    by_cases hz : a z ≤ 1 <;> simp [A,F,G,hz]
  unfold turnRead
  apply Continuous.sub
  · rw [hEval]
    exact hF.piecewise hBoundary hG
  · unfold loopRead
    fun_prop

end WP.V5.Brownian.BC.SelectedChildJoint
