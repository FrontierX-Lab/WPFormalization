import Papers.WP.Proof.Local.MarkedSumTail
import Papers.WP.Proof.Local.MarkedSpatialTaylor

/-! Exact cancellation of the common ancestral segment at each site. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


theorem peel_prefix {u v : List ℕ} (hu : u <+: v) (a : List ℕ) :
    peel u a <+: peel v a := by
  induction a generalizing u v with
  | nil => exact hu
  | cons i a ih =>
    obtain ⟨w,rfl⟩ := hu
    apply ih (u := ordinarySpatialBranchSuffix i u)
      (v := ordinarySpatialBranchSuffix i (u ++ w))
    cases u with
    | nil => exact List.nil_prefix
    | cons j u =>
      by_cases h : j = i
      · simp [ordinarySpatialBranchSuffix,h]
      simp [ordinarySpatialBranchSuffix,h]

theorem edge_prefix {u v : List ℕ} (hu : u <+: v) (z : Site) (x : Fin z.2.1 → ℝ) :
    edge u z x = 0 ∨ edge u z x = edge v z x := by
  obtain ⟨w,hw⟩ := peel_prefix hu z.1
  unfold edge
  rw [← hw]
  cases peel u z.1 <;> simp [ordinarySpatialFirstEdge]

theorem arm_power {u v : List ℕ} (hu : u <+: v) (z : Site) (x : Fin z.2.1 → ℝ)
    (r : ℕ) : |edge v z x - edge u z x| ^ (r+1) =
      |edge v z x| ^ (r+1) - |edge u z x| ^ (r+1) := by
  rcases edge_prefix hu z x with h|h <;> simp [h]

def armWeight (a : ℝ) (j : Bool) := if j then a else -a

def armPaths (u v : List ℕ) (j : Bool) := if j then v else u

theorem arm_site (u v : List ℕ) (a : ℝ) (z : Site) (x : Fin z.2.1 → ℝ) :
    pathFirstEdges (armWeight a) (markedPathTail (armPaths u v) z.1) x =
      a * (edge v z x - edge u z x) := by
  rw [linear_site (armWeight a) (armPaths u v) z x,Fintype.sum_bool]
  simp [armWeight,armPaths,sub_eq_add_neg,mul_add]

theorem arm_linear (u v : List ℕ) (a : ℝ) (t : FiniteTree) :
    pathLinearCombination (armWeight a) (armPaths u v) t =
      a * (ordinarySpatialRankLabel v t - ordinarySpatialRankLabel u t) := by
  simp [pathLinearCombination,armWeight,armPaths,sub_eq_add_neg,mul_add]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
