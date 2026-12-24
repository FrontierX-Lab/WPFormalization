import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalCubicAdmissibility
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedPhysicalTree
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteChainCompletion.Finite

/-! The original measured cubic and width-one fan yields a strict finite
BC tree by taking the actual two angles at each physical positive tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

open Common _root_.WP.V5.Brownian.BC.Geometry ComponentPruning

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Pos" => ActualOriginPositiveFanCell S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ (⊤ : ℝ≥0∞)

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

private theorem fin3_ne_cases (j k : Fin 3) (h : j ≠ k) :
    j = k + 1 ∨ j = k + 2 := by
  fin_cases j <;> fin_cases k <;> first | (left; rfl) | (right; rfl) | contradiction

/-- The reverse side of any far positive neighbour is its actual
incoming side relative to the same physical root. -/
theorem actual_origin_positive_child_mate_is_parent_side
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (t u : Pos) (j : Fin 3)
    (hNext : actualOriginPositiveNeighbor S i hf h t j = (.inl u : Cell))
    (hFar : let G := actualOriginReducedQuotientGraph S i hf h
      G.dist (.inr root) (.inl u) = G.dist (.inr root) (.inl t) + 1) :
    actualOriginQuotientSideMate S i hf (.inl t, j) =
      (.inl u, actualOriginParentSide S i hn hf hArea h root u) := by
  let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
  let m := actualOriginReducedSideMate S i hf h
  let d : D := ⟨(.inl t, j), trivial⟩
  let s := m d
  let l := s.val.2
  let k := actualOriginParentSide S i hn hf hArea h root u
  let G := actualOriginReducedQuotientGraph S i hf h
  let q := actualOriginPositiveNeighbor S i hf h u
  have hs : s = (⟨(.inl u, l), trivial⟩ : D) :=
    Subtype.ext (Prod.ext hNext rfl)
  have hQ : q l = (.inl t : Cell) := by
    change (m (⟨(.inl u, l),trivial⟩ : D)).val.1 = _
    rw [←hs]
    exact congrArg (fun p : D => p.val.1) (actual_origin_reduced_side_mate_involutive S i hf h d)
  have hNear : G.dist (.inr root) (q l) < G.dist (.inr root) (.inl u) := by
    rw [hQ,hFar]
    exact Nat.lt_succ_self _
  have hK : l = k := by
    by_contra hne
    have hK := (actual_origin_parent_side_children_dist S i hn hf hArea h root u).2
    rcases fin3_ne_cases l k hne with he | he
    · have hh : G.dist (.inr root) (q (k+1)) = G.dist (.inr root) (.inl u) + 1 := hK.1
      rw [he,hh] at hNear
      omega
    · have hh : G.dist (.inr root) (q (k+2)) = G.dist (.inr root) (.inl u) + 1 := hK.2
      rw [he,hh] at hNear
      omega
  change s.val = (.inl u, k)
  exact Prod.ext hNext hK

private theorem lift_opposite_parent_and_child (hf : FiniteArea) (t u : Pos) (j l : Fin 3)
    (hMate : actualOriginQuotientSideMate S i hf (.inl t, j) = (.inl u, l)) :
    ∃ g : Γ, ActualOriginOppositeLiftedSides S i (((.inl t : Cell),1),j)
      (((.inl u : Cell),g),l) := by
  let x : ActualOriginLiftedDirectedSide S i := ((.inl t,1),j)
  let y := actualOriginLiftedSideMate S i hf x
  have hProjection : (y.1.1,y.2) = ((.inl u : Cell),l) := hMate
  have hCell : y.1.1 = (.inl u : Cell) := congrArg Prod.fst hProjection
  have hSide : y.2 = l := congrArg Prod.snd hProjection
  have hy : y = (((.inl u : Cell),y.1.2),l) := Prod.ext (Prod.ext hCell rfl) hSide
  refine ⟨y.1.2,?_⟩
  rw [show (((.inl t : Cell),1),j) = x from rfl,←hy]
  exact actual_origin_lifted_side_mate_spec S i hf x

private theorem actual_origin_positive_cell_angles_bounds (t : Pos) (j : Fin 3) :
    let a := actualOriginPositiveCellAngles S i t j
    0 < a.1 ∧ 0 < a.2 ∧ a.1 + a.2 < Real.pi := by
  intro a
  let Q := actualOriginCyclicCornerFrame S i (.inl t) j
  have hz := actual_origin_center_angles_readout (Q⁻¹ • actualOriginPositiveCenterLift S i t.1)
  exact ⟨hz.1,hz.2.1,hz.2.2.1⟩

/-- Each node of the physical tree carries the original two
incoming-frame angles, with the physical left and right order. -/
def actualOriginRootedAngleBranch
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (v : Cell) : AngleTree :=
  (actualOriginRootedPhysicalBranch S i hn hf hArea h root v).map
    (fun q => actualOriginPositiveCellAngles S i q.1 q.2)

private theorem actual_origin_rooted_angle_branch_strict
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (v : Cell) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi)
    (hSum : match v with
      | .inr _ => True
      | .inl t =>
        let k := actualOriginParentSide S i hn hf hArea h root t
        let a := actualOriginPositiveCellAngles S i t k
        θ < a.1 + a.2) :
    let T := packAngleTree (actualOriginRootedAngleBranch S i hn hf hArea h root v)
    StrictAdmissible θ T.1 T.2 := by
  let G := actualOriginReducedQuotientGraph S i hf h
  let r : Cell := .inr root
  let B (v : Cell) := actualOriginRootedAngleBranch S i hn hf hArea h root v
  let Valid (v : Cell) (a : ℝ) : Prop :=
    match v with
    | .inr _ => True
    | .inl t =>
      let j := actualOriginParentSide S i hn hf hArea h root t
      let b := actualOriginPositiveCellAngles S i t j
      a < b.1 + b.2
  have hProof (d : ℕ) : ∀ w : Cell, Nat.card Cell - G.dist r w = d →
      ∀ a : ℝ, (0 ≤ a ∧ a < Real.pi) → Valid w a →
        StrictAdmissible a (packAngleTree (B w)).1 (packAngleTree (B w)).2 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hd a ha hV
      rcases w with t | t
      · let j := actualOriginParentSide S i hn hf hArea h root t
        let q := actualOriginPositiveNeighbor S i hf h t
        let ab := actualOriginPositiveCellAngles S i t j
        have hab := actual_origin_positive_cell_angles_bounds S i t j
        have hFar₁ : G.dist r (q (j+1)) = G.dist r (.inl t) + 1 :=
          (actual_origin_parent_side_children_dist S i hn hf hArea h root t).2.1
        have hFar₂ : G.dist r (q (j+2)) = G.dist r (.inl t) + 1 :=
          (actual_origin_parent_side_children_dist S i hn hf hArea h root t).2.2
        let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S i
        let _ := Fintype.ofFinite Cell
        obtain ⟨walk,hPath,hLength⟩ :=
          ((actual_origin_reduced_quotient_is_tree S i hn hf hArea h).1.connected r
            (q (j+1))).exists_path_of_dist
        have hBound : G.dist r (q (j+1)) < Nat.card Cell := by
          rw [←hLength,Nat.card_eq_fintype_card]
          exact hPath.length_lt
        have hRank₁ : Nat.card Cell - G.dist r (q (j+1)) < d := by omega
        have hRank₂ : Nat.card Cell - G.dist r (q (j+2)) < d := by omega
        have hLeft : Valid (q (j+1)) ab.1 := by
          generalize hChild : q (j+1) = u
          rcases u with u | u
          · let l := actualOriginParentSide S i hn hf hArea h root u
            have hMate := actual_origin_positive_child_mate_is_parent_side S i hn hf hArea h root
              t u (j+1) hChild (hChild ▸ hFar₁)
            obtain ⟨g,hG⟩ := lift_opposite_parent_and_child S i hf t u (j+1) l hMate
            exact actual_origin_lifted_left_child_strict_angle S i (h i).1 t u 1 g j l hG
          · trivial
        have hRight : Valid (q (j+2)) ab.2 := by
          generalize hChild : q (j+2) = u
          rcases u with u | u
          · let l := actualOriginParentSide S i hn hf hArea h root u
            have hMate := actual_origin_positive_child_mate_is_parent_side S i hn hf hArea h root
              t u (j+2) hChild (hChild ▸ hFar₂)
            obtain ⟨g,hG⟩ := lift_opposite_parent_and_child S i hf t u (j+2) l hMate
            exact actual_origin_lifted_right_child_strict_angle S i (h i).1 t u 1 g j l hG
          · trivial
        have hB : B (.inl t) = .node ab (B (q (j+1))) (B (q (j+2))) := by
          simp only [B,actualOriginRootedAngleBranch,actual_origin_rooted_physical_branch_node,
            BinaryTree.map]
          rfl
        rw [hB]
        refine FiniteChainCompletion.pack_node_strict a ab _ _ ha hab.1 hab.2.1 hV
          hab.2.2 ?_ ?_
        · exact ih _ hRank₁ _ rfl _ ⟨hab.1.le,by linarith only [hab.2.1,hab.2.2]⟩ hLeft
        · exact ih _ hRank₂ _ rfl _ ⟨hab.2.1.le,by linarith only [hab.1,hab.2.2]⟩ hRight
      · have hB : B (.inr t) = .nil := by
          simp only [B,actualOriginRootedAngleBranch,actual_origin_rooted_physical_branch_leaf,
            BinaryTree.map]
        rw [hB]
        exact ha
  exact hProof _ v rfl θ hθ hSum

/-- Rooting the original WP quotient fan at the actual retained corner
gives the original strictly admissible finite BC tree, with incoming
angle zero. -/
def actualOriginDecodedStrictFiniteTree
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    StrictFiniteTree 0 := by
  let v := actualOriginRootedHeadCell S i hf h root
  let T := packAngleTree (actualOriginRootedAngleBranch S i hn hf hArea h root v)
  refine ⟨T,actual_origin_rooted_angle_branch_strict S i hn hf hArea h root v 0
    ⟨le_rfl,Real.pi_pos⟩ ?_⟩
  cases v with
  | inl t =>
    have hb := actual_origin_positive_cell_angles_bounds S i t
      (actualOriginParentSide S i hn hf hArea h root t)
    exact add_pos hb.1 hb.2.1
  | inr _ => trivial

end WP.V5.Brownian.BC
