import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginReducedQuotientRooting
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.TreeIncidence

/-! Reading both actual cyclic child sides recursively gives the finite
ordered binary tree of the original physical fan. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i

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

/-- The physical incoming side of an original trivalent cell. -/
def actualOriginParentSide (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S)
    (root : ActualOriginNullFanCell S i) (t : ActualOriginPositiveFanCell S i) : Fin 3 :=
  (actual_origin_positive_has_ordered_children S i hn hf hArea h root t).exists.choose

/-- The original two cyclic children lie one farther from the same root. -/
theorem actual_origin_parent_side_children_dist (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (root : ActualOriginNullFanCell S i) (t : ActualOriginPositiveFanCell S i) :
    let G := actualOriginReducedQuotientGraph S i hf h
    let r : Cell := .inr root
    let v : Cell := .inl t
    let q := actualOriginPositiveNeighbor S i hf h t
    let k := actualOriginParentSide S i hn hf hArea h root t
    G.dist r (q k) < G.dist r v ∧
      G.dist r (q (k+1)) = G.dist r v + 1 ∧ G.dist r (q (k+2)) = G.dist r v + 1 :=
  (actual_origin_positive_has_ordered_children S i hn hf hArea h root t).exists.choose_spec

private theorem actual_origin_rooted_cell_dist_lt_count (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (root : ActualOriginNullFanCell S i) (v : Cell) :
    (actualOriginReducedQuotientGraph S i hf h).dist (.inr root) v < Nat.card Cell := by
  let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S i
  let _ := Fintype.ofFinite Cell
  have hTree := (actual_origin_reduced_quotient_is_tree S i hn hf hArea h).1
  obtain ⟨p,hp,hD⟩ := (hTree.connected (.inr root) v).exists_path_of_dist
  rw [←hD,Nat.card_eq_fintype_card]
  exact hp.length_lt

/-- The first actual cell after the unique retained root side. In the
three-cusp case this is itself the other retained physical cusp. -/
def actualOriginRootedHeadCell (hf : FiniteArea) (h : ActualOriginGenericLabelledGeometry S)
    (root : ActualOriginNullFanCell S i) : Cell :=
  (actualOriginReducedSideMate S i hf h ⟨(.inr root,0),rfl⟩).val.1

private def rootedPhysicalTreeFuel {V B : Type*} (next : V → Option (B × V × V)) :
    ℕ → V → BinaryTree B
  | 0, _ => .nil
  | m+1, v => match next v with
    | none => .nil
    | some (b,l,r) => .node b (rootedPhysicalTreeFuel next m l) (rootedPhysicalTreeFuel next m r)

private def actualOriginRootedPhysicalNext (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (r : ActualOriginNullFanCell S i) : Cell → Option ((ActualOriginPositiveFanCell S i × Fin 3) ×
      Cell × Cell)
  | .inr _ => none
  | .inl t =>
    let q := actualOriginPositiveNeighbor S i hf h t
    let k := actualOriginParentSide S i hn hf hArea h r t
    some ((t,k),q (k+1),q (k+2))

/-- The literal finite rooted binary branch; each internal node keeps
its original positive cell and the actual incoming cyclic side index. -/
def actualOriginRootedPhysicalBranch (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (r : ActualOriginNullFanCell S i) (v : Cell) :
    BinaryTree (ActualOriginPositiveFanCell S i × Fin 3) :=
  let G := actualOriginReducedQuotientGraph S i hf h
  rootedPhysicalTreeFuel (actualOriginRootedPhysicalNext S i hn hf hArea h r)
    (Nat.card Cell - G.dist (.inr r) v) v

/-- The chosen depth leaves every original retained cusp a literal leaf. -/
theorem actual_origin_rooted_physical_branch_leaf (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (r t : ActualOriginNullFanCell S i) :
    actualOriginRootedPhysicalBranch S i hn hf hArea h r (.inr t) = .nil := by
  let G := actualOriginReducedQuotientGraph S i hf h
  change rootedPhysicalTreeFuel (actualOriginRootedPhysicalNext S i hn hf hArea h r)
    (Nat.card Cell - G.dist (.inr r) (.inr t)) (.inr t) = .nil
  cases Nat.card Cell - G.dist (.inr r) (.inr t) <;> rfl

/-- The actual children fit within the finite depth exactly, so every
positive cell expands to its two original cyclically ordered branches. -/
theorem actual_origin_rooted_physical_branch_node (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (r : ActualOriginNullFanCell S i) (t : ActualOriginPositiveFanCell S i) :
    let q := actualOriginPositiveNeighbor S i hf h t
    let k := actualOriginParentSide S i hn hf hArea h r t
    actualOriginRootedPhysicalBranch S i hn hf hArea h r (.inl t) =
      .node (t,k) (actualOriginRootedPhysicalBranch S i hn hf hArea h r (q (k+1)))
        (actualOriginRootedPhysicalBranch S i hn hf hArea h r (q (k+2))) := by
  intro q k
  let G := actualOriginReducedQuotientGraph S i hf h
  let w := Nat.card Cell - G.dist (.inr r) (.inl t)
  let u := Nat.card Cell - G.dist (.inr r) (q (k+1))
  let v := Nat.card Cell - G.dist (.inr r) (q (k+2))
  have hPair : G.dist (.inr r) (q (k+1)) = G.dist (.inr r) (.inl t) + 1 ∧
      G.dist (.inr r) (q (k+2)) = G.dist (.inr r) (.inl t) + 1 :=
    (actual_origin_parent_side_children_dist S i hn hf hArea h r t).2
  have hL : G.dist (.inr r) (q (k+1)) < Nat.card Cell :=
    actual_origin_rooted_cell_dist_lt_count S i hn hf hArea h r (q (k+1))
  have hW : w = u+1 := by
    change Nat.card Cell - G.dist (.inr r) (.inl t) =
      Nat.card Cell - G.dist (.inr r) (q (k+1)) + 1
    omega
  have hU : u = v := by
    change Nat.card Cell - G.dist (.inr r) (q (k+1)) =
      Nat.card Cell - G.dist (.inr r) (q (k+2))
    rw [hPair.1,hPair.2]
  let next := actualOriginRootedPhysicalNext S i hn hf hArea h r
  change rootedPhysicalTreeFuel next w (.inl t) =
    .node (t,k) (rootedPhysicalTreeFuel next u (q (k+1))) (rootedPhysicalTreeFuel next v (q (k+2)))
  rw [hW,←hU]
  rfl

/-- The measured source tree is rooted at the actual marked old-root cusp. -/
def actualOriginRootedPhysicalTree (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    BinaryTree (ActualOriginPositiveFanCell S i × Fin 3) :=
  actualOriginRootedPhysicalBranch S i hn hf hArea h root (actualOriginRootedHeadCell S i hf h root)

end WP.V5.Brownian.BC
