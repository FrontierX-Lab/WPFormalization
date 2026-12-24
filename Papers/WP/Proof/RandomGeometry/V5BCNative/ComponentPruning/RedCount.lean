import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.PhysicalCut
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Positive actual angles force at most one retained original red leaf in
the downward component. If its incoming opposite angle is obtuse, no downward
red leaf remains; the implicit incoming red vertex is treated separately. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentPruning
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def allPositive : AngleTree→Prop :=
  BinaryTree.rec True (fun ab _ _ L R => ab∈positiveAngleTriangle ∧ L ∧ R)

theorem crop_red_node (ab : ℝ×ℝ) (l r : AngleTree) :
    retainedRedLeaves (crop (.node ab l r))=
      (if cutAt ab.1 l then 0 else retainedRedLeaves (crop l))+
      (if cutAt ab.2 r then 0 else retainedRedLeaves (crop r)) := by
  classical
  change retainedRedLeaves (.cubic ab
    (if cutAt ab.1 l then .blackLeaf l else crop l)
    (if cutAt ab.2 r then .blackLeaf r else crop r))=_
  split_ifs <;> rfl

theorem retained_branch_le_one (a : ℝ) (t : AngleTree) (ht : retainedRedLeaves (crop t)≤1) :
    (if cutAt a t then 0 else retainedRedLeaves (crop t))≤1 := by
  classical
  split_ifs <;> omega

theorem retained_branch_zero (a : ℝ) (t : AngleTree) (ha : a≤Real.pi/2)
    (ht : ¬incomingNonobtuse t → retainedRedLeaves (crop t)=0) :
    (if cutAt a t then 0 else retainedRedLeaves (crop t))=0 := by
  classical
  by_cases hc : cutAt a t
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    exact ht (fun h => hc ⟨ha,h⟩)

theorem crop_red_bound (t : AngleTree) : allPositive t →
    retainedRedLeaves (crop t)≤1 ∧
      (¬incomingNonobtuse t → retainedRedLeaves (crop t)=0) := by
  classical
  induction t with
  | nil =>
    intro _
    refine ⟨le_rfl,?_⟩
    intro h
    exact False.elim (h trivial)
  | node ab l r hl hr =>
    rintro ⟨hab,hL,hR⟩
    obtain ⟨hl1,hl0⟩ := hl hL
    obtain ⟨hr1,hr0⟩ := hr hR
    have hlb := retained_branch_le_one ab.1 l hl1
    have hrb := retained_branch_le_one ab.2 r hr1
    constructor
    · rw [crop_red_node]
      by_cases ha : ab.1≤Real.pi/2
      · rw [retained_branch_zero ab.1 l ha hl0,zero_add]
        exact hrb
      · have hb : ab.2≤Real.pi/2 := by linarith [hab.2.2]
        rw [retained_branch_zero ab.2 r hb hr0,add_zero]
        exact hlb
    · intro hn
      change ¬Real.pi/2≤ab.1+ab.2 at hn
      have hs : ab.1+ab.2<Real.pi/2 := lt_of_not_ge hn
      have ha : ab.1≤Real.pi/2 := by linarith [hab.2.1]
      have hb : ab.2≤Real.pi/2 := by linarith [hab.1]
      rw [crop_red_node,retained_branch_zero ab.1 l ha hl0,
        retained_branch_zero ab.2 r hb hr0]

theorem strict_decode_allPositive (s : Shape) : ∀ θ : ℝ,∀ x : Coordinates s,
    StrictAdmissible θ s x → allPositive (decode s x) := by
  induction s with
  | nil => intro θ x hx; trivial
  | node u l r hl hr =>
    cases u
    intro θ x hx
    exact ⟨⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2.1⟩,
      hl _ _ hx.2.2.2.2.2.2.1,hr _ _ hx.2.2.2.2.2.2.2⟩

theorem cropFiniteTree_red_bound (θ : ℝ) (t : FiniteTree) (ht : StrictAdmissible θ t.1 t.2) :
    retainedRedLeaves (cropFiniteTree t)≤1 :=
  (crop_red_bound (decode t.1 t.2) (strict_decode_allPositive t.1 θ t.2 ht)).1

end WP.V5.Brownian.BC.ComponentPruning
