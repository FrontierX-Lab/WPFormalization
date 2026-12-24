import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLadderRecords
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWord

/-! The depth-first height of each original ordinary blob is the weak
ladder-record count of the same full physical black-child arity word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private def ordinaryPreorderChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem ordinaryPreorderChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (ordinaryPreorderChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

/-- The depth at each actual ordinary blob in the original black-port
preorder. Each child is the unchanged physical angular subtree. -/
def actualOrdinaryPreorderDepthWord (t : OrdinaryExplorationTree) : List ℕ :=
  let r := ordinaryRootReadout t.val.val
  0 :: ((ordinaryRootBlackOrder r.1).flatMap fun j =>
    actualOrdinaryPreorderDepthWord (ordinaryPreorderChild t j)).map Nat.succ
termination_by t.val.val.1.numLeaves
decreasing_by exact ordinaryPreorderChild_size t j

private theorem actual_ordinary_degree_read (t : OrdinaryExplorationTree) :
    ReadsOffspringWord 1 (ordinaryDegreeWordReadout t.val.val) 0 := by
  rw [ordinaryDegreeWordReadout_eq_actual]
  exact actualOrdinaryLexicographicDegreeWord_read t

private theorem ordinaryPreorder_depth_flatMap {α : Type} (ports : List α)
    (word depth : α → List ℕ)
    (hRead : ∀ j, ReadsOffspringWord 1 (word j) 0)
    (hProps : ∀ j, (depth j).length = (word j).length ∧
      ∀ i < (word j).length, (depth j)[i]? = some (ordinaryArityLadderCount (word j) i)) :
    (ports.flatMap depth).length = (ports.flatMap word).length ∧
      ∀ i < (ports.flatMap word).length,
        (ports.flatMap depth)[i]? = some (ordinaryArityLadderCount (ports.flatMap word) i) := by
  induction ports with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨hLen,hRecord⟩ := hProps j
    obtain ⟨hRestLen,hRest⟩ := ih
    simp only [List.flatMap_cons]
    refine ⟨by simp only [List.length_append,hLen,hRestLen],?_⟩
    intro i hi
    by_cases hFirst : i < (word j).length
    · have hD : i < (depth j).length := hLen.symm ▸ hFirst
      rw [List.getElem?_append_left hD,ordinaryArityLadderCount_append_first _ _ _ hFirst.le]
      exact hRecord i hFirst
    · let m := i - (word j).length
      have hI : i = (word j).length + m := by dsimp [m]; omega
      have hm : m < (rest.flatMap word).length := by
        rw [List.length_append,hI] at hi
        omega
      have hD : (depth j).length ≤ i := by rw [hLen]; omega
      rw [List.getElem?_append_right hD,hLen,hI,Nat.add_sub_cancel_left,
        ordinaryArityLadderCount_skip_completed _ _ (hRead j)]
      exact hRest m hm

set_option maxHeartbeats 500000 in
-- The recursive angular child type is indexed by the original finite patch.
/-- At every actual ordinary vertex, its blob depth is the weak reversed
ladder-record count of the corresponding original arity trajectory. -/
theorem actualOrdinaryPreorderDepthWord_ladder (t : OrdinaryExplorationTree) :
    (actualOrdinaryPreorderDepthWord t).length = (ordinaryDegreeWordReadout t.val.val).length ∧
      ∀ i < (ordinaryDegreeWordReadout t.val.val).length,
        (actualOrdinaryPreorderDepthWord t)[i]? =
          some (ordinaryArityLadderCount (ordinaryDegreeWordReadout t.val.val) i) := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let P := ordinaryRootBlackOrder r.1
    let word j := ordinaryDegreeWordReadout (ordinaryPreorderChild t j).val.val
    let depth j := actualOrdinaryPreorderDepthWord (ordinaryPreorderChild t j)
    have hW : ordinaryDegreeWordReadout t.val.val = P.length :: P.flatMap word :=
      ordinaryDegreeWordReadout_eq_throughRoot t
    have hD : actualOrdinaryPreorderDepthWord t = 0 :: (P.flatMap depth).map Nat.succ := by
      rw [actualOrdinaryPreorderDepthWord]
    have hProps := ordinaryPreorder_depth_flatMap P word depth
      (fun j => actual_ordinary_degree_read (ordinaryPreorderChild t j))
      (fun j => ih _ (ordinaryPreorderChild_size t j))
    have hRead := actual_ordinary_degree_read t
    rw [hW] at hRead
    rw [hW,hD]
    refine ⟨by simp only [List.length_cons,List.length_map,hProps.1],?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have hI : i < (P.flatMap word).length := by
        simp only [List.length_cons] at hi
        omega
      rw [ordinaryArityLadderCount_cons_root _ _ hRead i hI]
      simp only [List.getElem?_cons_succ,List.getElem?_map,hProps.2 i hI,Option.map_some]

/-- Both original word coordinates are still present at the boundary where
the arity projection reads the actual ordinary depth. -/
theorem actualOrdinaryMarkedWordReadout_preorder_height (t : OrdinaryExplorationTree) (i : ℕ)
    (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    (actualOrdinaryPreorderDepthWord t)[i]? =
      some (ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i) := by
  rw [ordinaryMarkedWordReadout_map_fst]
  apply (actualOrdinaryPreorderDepthWord_ladder t).2
  rw [← ordinaryMarkedWordReadout_map_fst,List.length_map]
  exact hi

end WP.V5.Brownian.BC.OrdinaryOffspring
