import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLastTerminalRecovery
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOriginCornerWords

/-! The physically ordered origin relation omits precisely one actual terminal
leaf and retains a square real coordinate carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding CyclicReroot OpeningHead
open WP.V5.Brownian.BC.Geometry

/-- The actual rightmost terminal index of a fixed shape. -/
def actualFiniteShapeRightmostTerminal : (s : Shape) → LeafNodeIndex s
  | .nil => ()
  | .node _ _ r => .inr (actualFiniteShapeRightmostTerminal r)

/-- The indexed original terminal order, using the literal child embeddings. -/
def actualFiniteShapeTerminalOrder : (s : Shape) → List (LeafNodeIndex s)
  | .nil => [()]
  | .node _ l r =>
    (actualFiniteShapeTerminalOrder l).map Sum.inl ++ (actualFiniteShapeTerminalOrder r).map Sum.inr

/-- The exact terminal order, leaving the rightmost leaf for the trace equation. -/
def actualFiniteShapeTerminalPrefixOrder : (s : Shape) → List (LeafNodeIndex s)
  | .nil => []
  | .node _ l r =>
    (actualFiniteShapeTerminalOrder l).map Sum.inl ++
      (actualFiniteShapeTerminalPrefixOrder r).map Sum.inr

theorem actual_finite_shape_terminal_order_last (s : Shape) :
    actualFiniteShapeTerminalOrder s =
      actualFiniteShapeTerminalPrefixOrder s ++ [actualFiniteShapeRightmostTerminal s] := by
  induction s with
  | nil => rfl
  | node a l r _ hr =>
    simp only [actualFiniteShapeTerminalOrder,actualFiniteShapeTerminalPrefixOrder,
      actualFiniteShapeRightmostTerminal,hr,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc]

theorem actual_finite_shape_rightmost_not_in_prefix (s : Shape) :
    actualFiniteShapeRightmostTerminal s ∉ actualFiniteShapeTerminalPrefixOrder s := by
  induction s with
  | nil => simp [actualFiniteShapeTerminalPrefixOrder]
  | node a l r _ hr =>
    intro h
    change Sum.inr (actualFiniteShapeRightmostTerminal r) ∈
      (actualFiniteShapeTerminalOrder l).map Sum.inl ++
        (actualFiniteShapeTerminalPrefixOrder r).map Sum.inr at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,_,he⟩ := List.mem_map.mp h
      cases he
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hr (Sum.inr.inj he ▸ hi)

/-- The actual named terminal coordinates independent of the root fold and trace equation. -/
abbrev ActualFiniteWPFreeTerminal (s : Shape) :=
  {i : LeafNodeIndex s // i ≠ actualFiniteShapeRightmostTerminal s}

private theorem leaves_eq_nodes_succ (s : Shape) : s.numLeaves = s.numNodes + 1 := by
  induction s with
  | nil => rfl
  | node a l r hl hr =>
    simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]
    omega

theorem actual_finite_wp_free_terminal_card (s : Shape) :
    Nat.card (ActualFiniteWPFreeTerminal s) = s.numNodes := by
  classical
  let i := actualFiniteShapeRightmostTerminal s
  let e : ({j : LeafNodeIndex s // j = i} ⊕ ActualFiniteWPFreeTerminal s) ≃ LeafNodeIndex s :=
    Equiv.sumCompl (fun j => j = i)
  have hCard := Nat.card_congr e
  rw [Nat.card_sum,leafNodeIndex_card,leaves_eq_nodes_succ] at hCard
  have hOne : Nat.card {j : LeafNodeIndex s // j = i} = 1 := by
    let e₁ : {j : LeafNodeIndex s // j = i} ≃ Unit :=
      Equiv.ofUnique _ _
    exact (Nat.card_congr e₁).trans Nat.card_unique
  rw [hOne] at hCard
  omega

private def actualTerminalAddress (s : Shape) (i : LeafNodeIndex s) : List Bool :=
  nodeAddress s (embedLeafNode s i)

theorem actual_finite_shape_rightmost_address (s : Shape) :
    actualTerminalAddress s (actualFiniteShapeRightmostTerminal s) =
      actualFiniteShapeLastTerminal s := by
  induction s with
  | nil => rfl
  | node a l r _ hr =>
    change true :: actualTerminalAddress r (actualFiniteShapeRightmostTerminal r) =
      true :: actualFiniteShapeLastTerminal r
    rw [hr]

private theorem original_leafAddress (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s) :
    (actualLeafIndexEquiv ⟨s, x⟩ (.inr i)).val.val = some (actualTerminalAddress s i) := by
  change (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr (.inr i)))).val = _
  rw [vertexPartition_leaf]
  rfl

/-- The original positive terminal product in the common shape's free alphabet. -/
def actualFiniteShapeTerminalWord (s : Shape) : FreeGroup (LeafIndex s) :=
  ((actualFiniteShapeTerminalOrder s).map fun i => FreeGroup.of (.inr i)).prod

/-- The original fold product with the rightmost terminal omitted. -/
def actualFiniteShapePrefixWord (s : Shape) : FreeGroup (LeafIndex s) :=
  ((actualFiniteShapeTerminalPrefixOrder s).map fun i => FreeGroup.of (.inr i)).prod

theorem actual_finite_shape_terminal_word_eq_prefix (s : Shape) :
    actualFiniteShapeTerminalWord s =
      actualFiniteShapePrefixWord s *
        FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)) := by
  rw [actualFiniteShapeTerminalWord,actual_finite_shape_terminal_order_last,
    List.map_append,List.prod_append]
  simp [actualFiniteShapePrefixWord]

private theorem actual_ordered_word_eq_terminal_address_product (s : Shape) (p : List Bool) :
    actualFiniteOrderedLeafWord s p =
      ((actualFiniteShapeTerminalOrder s).map fun i =>
        FreeGroup.of (some (p ++ actualTerminalAddress s i))).prod := by
  induction s generalizing p with
  | nil => simp [actualFiniteOrderedLeafWord,actualFiniteShapeTerminalOrder,actualTerminalAddress,
    nodeAddress]
  | node a l r hl hr =>
    simp only [actualFiniteOrderedLeafWord,actualFiniteShapeTerminalOrder,List.map_append,
      List.map_map,List.prod_append]
    rw [hl,hr]
    congr 2 <;> simp [Function.comp_def,actualTerminalAddress,embedLeafNode,nodeAddress,
      List.append_assoc]

/-- The physical ordered period's address word is exactly the shared
terminal product evaluated in the original fixed shape. -/
theorem actual_finite_shape_terminal_word_address (s : Shape) (x : Coordinates s) :
    FreeGroup.map (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val)
      (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) (actualFiniteShapeTerminalWord s)) =
        actualFiniteOrderedLeafWord s [] := by
  rw [actual_ordered_word_eq_terminal_address_product,actualFiniteShapeTerminalWord]
  rw [map_list_prod,map_list_prod]
  have hF : (⇑(FreeGroup.map (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val)) ∘
       ⇑(FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)) ∘
         fun i : LeafNodeIndex s => FreeGroup.of (.inr i)) =
      fun i => FreeGroup.of (some (actualTerminalAddress s i)) := by
    funext i
    simp only [Function.comp_apply,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of]
    exact congrArg FreeGroup.of (original_leafAddress s x i)
  simp only [List.map_map,List.nil_append,hF]

end WP.V5.Brownian.BC.FiniteForestGeometry
