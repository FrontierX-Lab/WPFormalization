import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPreorderHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularBranching

/-! The genuine ordinary labelled preorder and its alternating two-type
embedding. The intermediate type-one vertices carry the same label as their
unique type-zero child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- One original ordinary vertex in lexicographic order. -/
structure OrdinarySpatialVisit where
  arity : ℕ
  depth : ℕ
  label : ℝ

private def spatialPreorderChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem spatialPreorderChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (spatialPreorderChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

/-- The actual original angular tree, retaining ordinary arity, original
black depth and the accumulated true signed label at each black vertex. -/
def ordinarySpatialPreorder (t : OrdinaryExplorationTree) (d : ℕ) (L : ℝ) :
    List OrdinarySpatialVisit :=
  let r := ordinaryRootReadout t.val.val
  let children := ordinaryRootBlackOrder r.1
  ⟨children.length,d,L⟩ :: children.flatMap fun j =>
    ordinarySpatialPreorder (spatialPreorderChild t j) (d + 1)
      (L + actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j))
termination_by t.val.val.1.numLeaves
decreasing_by exact spatialPreorderChild_size t j

/-- The labelled ordinary preorder has the original ordinary offspring word
and the original black-height word, with the specified initial depth. -/
theorem ordinarySpatialPreorder_projections (t : OrdinaryExplorationTree) (d : ℕ) (L : ℝ) :
    (ordinarySpatialPreorder t d L).map OrdinarySpatialVisit.arity =
      ordinaryDegreeWordReadout t.val.val ∧
    (ordinarySpatialPreorder t d L).map OrdinarySpatialVisit.depth =
      (actualOrdinaryPreorderDepthWord t).map (d + ·) := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing d L with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let children := ordinaryRootBlackOrder r.1
    let label (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      L + actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j)
    have hP (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      ih (spatialPreorderChild t j) (spatialPreorderChild_size t j) (d+1) (label j)
    have hWord : ordinarySpatialPreorder t d L =
        ⟨children.length,d,L⟩ ::
          children.flatMap (fun j => ordinarySpatialPreorder (spatialPreorderChild t j)
            (d+1) (label j)) := by rw [ordinarySpatialPreorder]
    have hDepth : actualOrdinaryPreorderDepthWord t =
        0 :: (children.flatMap
          (fun j => actualOrdinaryPreorderDepthWord (spatialPreorderChild t j))).map Nat.succ := by
      rw [actualOrdinaryPreorderDepthWord]
      rfl
    constructor
    · rw [hWord,ordinaryDegreeWordReadout_eq_throughRoot]
      simp only [List.map_cons, List.map_flatMap, ordinaryForestWords]
      congr 1
      apply congrArg (List.flatMap · children)
      funext j
      exact (hP j).1
    · rw [hWord,hDepth]
      simp only [List.map_cons,List.map_flatMap,List.map_map,Nat.add_zero]
      change d :: children.flatMap (fun j =>
          (ordinarySpatialPreorder (spatialPreorderChild t j) (d+1) (label j)).map
            OrdinarySpatialVisit.depth) =
        d :: children.flatMap (fun j =>
          (actualOrdinaryPreorderDepthWord (spatialPreorderChild t j)).map ((d + ·) ∘ Nat.succ))
      congr 1
      apply congrArg (List.flatMap · children)
      funext j
      rw [(hP j).2]
      congr 1
      funext n
      change d + 1 + n = d + (n + 1)
      omega

/-- A visit in the alternating two-type plane tree. Type zero is black. -/
structure AlternatingSpatialVisit where
  typeOne : Bool
  arity : ℕ
  depth : ℕ
  label : ℝ

private def ordinaryTypeZero (v : OrdinarySpatialVisit) : AlternatingSpatialVisit :=
  ⟨false,v.arity,2 * v.depth,v.label⟩

private def ordinaryTypeOne (v : OrdinarySpatialVisit) : AlternatingSpatialVisit :=
  ⟨true,1,2 * v.depth - 1,v.label⟩

/-- Insert a unary type-one vertex on every original ordinary edge. The
real displacement occurs on the edge to type one, followed by zero. -/
def alternatingSpatialPreorder : List OrdinarySpatialVisit → List AlternatingSpatialVisit
  | [] => []
  | v :: rest => ordinaryTypeZero v ::
    rest.flatMap (fun z => [ordinaryTypeOne z, ordinaryTypeZero z])

def ordinaryTwoTypeSpatialPreorder (t : OrdinaryExplorationTree) (L : ℝ) :
    List AlternatingSpatialVisit :=
  alternatingSpatialPreorder (ordinarySpatialPreorder t 0 L)

private theorem reads_insert_unary {a b : ℕ} {w : List ℕ} (h : ReadsOffspringWord a w b) :
    ReadsOffspringWord a (w.flatMap (fun k => [1,k])) b := by
  induction h with
  | empty a => exact .empty a
  | @step a k b w h ih =>
    change ReadsOffspringWord (a+1) (1 :: k :: _) b
    exact .step (.step ih)

/-- The two-type word is a valid plane-tree preorder on the same original
tree, rather than a reordering of its labelled vertices. -/
theorem ordinaryTwoTypeSpatialPreorder_reads (t : OrdinaryExplorationTree) (L : ℝ) :
    ReadsOffspringWord 1 ((ordinaryTwoTypeSpatialPreorder t L).map AlternatingSpatialVisit.arity)
      0 := by
  have hRead := actualOrdinaryLexicographicDegreeWord_read t
  rw [← ordinaryDegreeWordReadout_eq_actual,
    ← (ordinarySpatialPreorder_projections t 0 L).1] at hRead
  unfold ordinaryTwoTypeSpatialPreorder
  generalize h : ordinarySpatialPreorder t 0 L = w at hRead ⊢
  cases w with
  | nil => simpa [alternatingSpatialPreorder] using hRead
  | cons v w =>
    simp only [List.map_cons] at hRead
    cases hRead with
    | step h =>
      apply ReadsOffspringWord.step
      simpa only [alternatingSpatialPreorder,ordinaryTypeZero,ordinaryTypeOne,
        List.map_cons,
        List.map_nil,List.map_flatMap,List.flatMap_map,Function.comp_apply]
        using reads_insert_unary h

/-- Each black visit is exactly preserved in order, with doubled depth. -/
theorem ordinaryTwoTypeSpatialPreorder_blackVisits (t : OrdinaryExplorationTree) (L : ℝ) :
    (ordinaryTwoTypeSpatialPreorder t L).filter (fun v => !v.typeOne) =
      (ordinarySpatialPreorder t 0 L).map ordinaryTypeZero := by
  unfold ordinaryTwoTypeSpatialPreorder
  generalize ordinarySpatialPreorder t 0 L = w
  cases w with
  | nil => rfl
  | cons v w =>
    have hRest :
        ((w.flatMap fun z => [ordinaryTypeOne z,ordinaryTypeZero z]).filter
          (fun v => !v.typeOne)) = w.map ordinaryTypeZero := by
      induction w with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.filter_cons,
          ordinaryTypeOne,Bool.not_true,Bool.false_eq_true,↓reduceIte,
          ordinaryTypeZero,Bool.not_false,List.map_cons]
        exact congrArg (List.cons (ordinaryTypeZero x)) ih
    simpa only [alternatingSpatialPreorder,List.filter_cons,ordinaryTypeZero,Bool.not_false,
      ↓reduceIte,List.map_cons] using congrArg (List.cons (ordinaryTypeZero v)) hRest

/-- Each nonroot original visit has exactly one preceding type-one visit. -/
theorem ordinaryTwoTypeSpatialPreorder_length (t : OrdinaryExplorationTree) (L : ℝ) :
    (ordinaryTwoTypeSpatialPreorder t L).length =
      2 * (ordinaryDegreeWordReadout t.val.val).length - 1 := by
  rw [← (ordinarySpatialPreorder_projections t 0 L).1, List.length_map]
  unfold ordinaryTwoTypeSpatialPreorder
  generalize ordinarySpatialPreorder t 0 L = w
  cases w with
  | nil => rfl
  | cons v w =>
    have h : (w.flatMap fun z => [ordinaryTypeOne z,ordinaryTypeZero z]).length = 2 * w.length := by
      induction w with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
        omega
    simp only [alternatingSpatialPreorder,List.length_cons,h]
    omega

private theorem alternate_pairs_at_odd (w : List OrdinarySpatialVisit) (i : ℕ) :
    (w.flatMap fun z => [ordinaryTypeOne z, ordinaryTypeZero z])[2 * i + 1]? =
      w[i]?.map ordinaryTypeZero := by
  induction w generalizing i with
  | nil => simp
  | cons v rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : 2 * i.succ + 1 = (2 * i + 1).succ.succ := by omega
      rw [hi]
      exact ih i

/-- The genuine (i)-th black vertex occurs at index (2i) in the embedded
tree. Its label is unchanged and its depth doubles. -/
theorem ordinaryTwoTypeSpatialPreorder_blackVisit_at (t : OrdinaryExplorationTree)
    (L : ℝ) (i : ℕ) :
    (ordinaryTwoTypeSpatialPreorder t L)[2 * i]? =
      (ordinarySpatialPreorder t 0 L)[i]?.map ordinaryTypeZero := by
  unfold ordinaryTwoTypeSpatialPreorder
  generalize ordinarySpatialPreorder t 0 L = w
  cases w with
  | nil => simp [alternatingSpatialPreorder]
  | cons v w =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : 2 * i.succ = (2 * i + 1).succ := by omega
      rw [hi]
      exact alternate_pairs_at_odd w i

/-- Every type-one record has one child in the actual alternating word. -/
theorem ordinaryTwoTypeSpatialPreorder_typeOne_arity (t : OrdinaryExplorationTree)
    (L : ℝ) (v : AlternatingSpatialVisit) (hv : v ∈ ordinaryTwoTypeSpatialPreorder t L)
    (hType : v.typeOne = true) : v.arity = 1 := by
  unfold ordinaryTwoTypeSpatialPreorder at hv
  generalize ordinarySpatialPreorder t 0 L = w at hv
  cases w with
  | nil => simp [alternatingSpatialPreorder] at hv
  | cons v₀ rest =>
    simp only [alternatingSpatialPreorder, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil,or_false] at hv
    rcases hv with rfl | ⟨w, _, rfl | rfl⟩
    · simp [ordinaryTypeZero] at hType
    · rfl
    · simp [ordinaryTypeZero] at hType

end WP.V5.Brownian.BC.OrdinaryOffspring
