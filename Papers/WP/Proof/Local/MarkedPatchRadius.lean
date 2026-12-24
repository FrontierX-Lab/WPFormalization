import Papers.WP.Proof.Local.MarkedDegreeTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPatchVisitCount

/-! Bound the number of visits to every retained patch by the maximum arity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

open ComponentPruning

def patchRadius (N : ℕ) := 4 * (scaleRoot N ^ 8 + 1) + 2

def patchControl (N : ℕ) (t : FiniteTree) : Prop :=
  ∀ v : OrdinaryExplorationTree, v.val.val = t → ∀ p ∈ actualOrdinaryPreorderPortPaths v,
    ∀ u : OrdinaryExplorationTree, treeAfter (WP.V5.Brownian.BC.decode t.1 t.2) p.flatten =
      some (WP.V5.Brownian.BC.decode u.val.val.1 u.val.val.2) →
      (ordinaryRootPhysicalVisitCount u.val.val : ℝ) ≤ patchRadius N

theorem subtree_mark_mem (v u : OrdinaryExplorationTree) {p : List (List Bool)}
    (hp : p ∈ actualOrdinaryPreorderPortPaths v)
    (h : treeAfter (WP.V5.Brownian.BC.decode v.val.val.1 v.val.val.2) p.flatten =
      some (WP.V5.Brownian.BC.decode u.val.val.1 u.val.val.2)) :
    ordinaryRootDegreeMark (ordinaryRootReadout u.val.val).1 ∈
      ordinaryMarkedWordReadout v.val.val := by
  obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨z,b,c,hz,_,hw⟩ := actualOrdinaryPreorderPortPaths_subtree_marked_block v i p
    (by rw [List.getElem?_eq_getElem hi,hp])
  have he : z.val.val = u.val.val :=
    angleTreeEquiv.symm.injective (Option.some.inj (hz.symm.trans h))
  rw [hw,he]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [ordinaryMarkedWordReadout_eq_throughRoot,ordinaryMarkedForestWords]
  exact List.mem_cons_self

theorem patchControl_of_degree {J N : ℕ} {t : FiniteTree}
    (hw : (ordinaryMarkedWordReadout t).length ≤ J * N) (he : t ∉ degreeOverflow J N) :
    patchControl N t := by
  rintro v rfl p hp u hu
  let m := ordinaryRootDegreeMark (ordinaryRootReadout u.val.val).1
  have hd : (m.1:ℝ) ≤ scaleRoot N ^ 8 + 1 := by
    by_contra! hb
    have hg : scaleRoot N ^ 8 ≤ |(m.1:ℝ) - 1| :=
      (show scaleRoot N ^ 8 ≤ (m.1:ℝ) - 1 by linarith).trans (le_abs_self _)
    apply he
    refine ⟨hw,m,subtree_mark_mem v u hp hu, ENNReal.ofReal_le_ofReal ?_⟩
    rw [← scaleRoot_size, ← pow_mul, mul_comm 64 8, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hg _
  have h₁ : (ordinaryRootPhysicalVisitCount u.val.val : ℝ) ≤ 4 * (m.1:ℝ) + 2 := by
    exact_mod_cast ordinaryRootPhysicalVisitCount_le_degree u.val.val
  unfold patchRadius
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
