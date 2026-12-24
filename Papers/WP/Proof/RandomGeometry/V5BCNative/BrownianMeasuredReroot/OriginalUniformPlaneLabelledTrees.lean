import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDyckContour
import Mathlib.Data.List.OfFn
import Mathlib.Probability.Distributions.Uniform

/-! The uniform labelled plane trees used by the classical pointed
quadrangulation construction carry one independent uniform increment
on each original edge of the unrestricted plane contour. -/

noncomputable section
set_option autoImplicit false

open DyckStep Set
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

abbrev PlaneShape (n : ℕ) := {w : DyckWord // w.semilength = n}

/-- Ordered plane shape with one mark in `Fin 3` for each edge. -/
abbrev PlaneLabelledTree (n : ℕ) := PlaneShape n × (Fin n → Fin 3)

private instance (n : ℕ) : Nonempty (PlaneShape n) := by
  let star : ℕ → PlaneForest := Nat.rec .nil (fun _ f => .node () .nil f)
  have hStar (k : ℕ) : (star k).numNodes = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change 0 + (star k).numNodes + 1 = k + 1
      rw [ih,Nat.zero_add]
  refine ⟨⟨DyckWord.ofTree (star n),?_⟩⟩
  rw [← DyckWord.numNodes_toTree,DyckWord.toTree_ofTree,hStar]

/-- The exact cardinality of the unrestricted labelled tree family. -/
theorem planeLabelledTree_card (n : ℕ) :
    Fintype.card (PlaneLabelledTree n) = catalan n * 3^n := by
  rw [Fintype.card_prod,DyckWord.card_dyckWord_semilength_eq_catalan,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]

/-- The original finite uniform distribution on plane shapes and edge marks. -/
def uniformPlaneLabelledTree (n : ℕ) : PMF (PlaneLabelledTree n) := PMF.uniformOfFintype _

/-- The uniform labelled tree factors into its uniform shape and uniform
mark vector without geometric or valence weights. -/
theorem uniformPlaneLabelledTree_apply (n : ℕ) (w : PlaneShape n) (m : Fin n → Fin 3) :
    uniformPlaneLabelledTree n (w,m) =
      PMF.uniformOfFintype (PlaneShape n) w * PMF.uniformOfFintype (Fin n → Fin 3) m := by
  simp only [uniformPlaneLabelledTree,PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul]
  exact ENNReal.mul_inv (by simp) (by simp)

/-- Decorate the actual edges in their original first-visit order.
The head goes to the first child, then come its children and its siblings. -/
def attachPlaneEdgeMarks : (t : PlaneForest) → (Fin t.numNodes → Fin 3) → BinaryTree (Fin 3)
  | .nil, _ => .nil
  | .node _ l r, marks =>
      .node (marks ⟨0,by simp⟩)
        (attachPlaneEdgeMarks l (fun i => marks (Fin.castAdd r.numNodes i).succ))
        (attachPlaneEdgeMarks r (fun j => marks (Fin.natAdd l.numNodes j).succ))

/-- Edge marks in the order in which the plane contour first encounters them. -/
def planeMarkOrder : BinaryTree (Fin 3) → List (Fin 3)
  | .nil => []
  | .node a children siblings => a :: (planeMarkOrder children ++ planeMarkOrder siblings)

/-- Decoration consumes each original mark once in order. -/
theorem attachPlaneEdgeMarks_markOrder (t : PlaneForest) (m : Fin t.numNodes → Fin 3) :
    planeMarkOrder (attachPlaneEdgeMarks t m) = List.ofFn m := by
  induction t with
  | nil =>
    change (Fin 0 → Fin 3) at m
    change [] = List.ofFn (n := 0) m
    rw [List.ofFn_zero]
  | node u l r ihl ihr =>
    change (Fin (l.numNodes + r.numNodes + 1) → Fin 3) at m
    change planeMarkOrder (attachPlaneEdgeMarks (.node u l r) m) =
      List.ofFn (n := l.numNodes + r.numNodes + 1) m
    rw [List.ofFn_succ,List.ofFn_add]
    simp only [attachPlaneEdgeMarks,planeMarkOrder,ihl,ihr]
    congr 1 <;> first | rfl | exact congrArg m (Fin.ext (by simp))

/-- Decoration preserves the full ordered tree, including the sibling lists. -/
theorem attachPlaneEdgeMarks_forget (t : PlaneForest) (m : Fin t.numNodes → Fin 3) :
    BinaryTree.map (fun _ => ()) (attachPlaneEdgeMarks t m) = t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u
    simp [attachPlaneEdgeMarks,BinaryTree.map,ihl,ihr]

def originalPlaneSpatialTree {n : ℕ} (q : PlaneLabelledTree n) : BinaryTree (Fin 3) :=
  attachPlaneEdgeMarks q.1.val.toTree
    (fun i => q.2 (Fin.cast ((DyckWord.numNodes_toTree q.1.val).trans q.1.property) i))

theorem originalPlaneSpatialTree_forget {n : ℕ} (q : PlaneLabelledTree n) :
    BinaryTree.map (fun _ => ()) (originalPlaneSpatialTree q) = q.1.val.toTree :=
  attachPlaneEdgeMarks_forget _ _

/-- Integer label of an actual plane address. The child mark is added
only on entry into that child. Advancing to its sibling keeps the root label. -/
def planeAddressLabel : BinaryTree (Fin 3) → ℤ → PlaneAddress → Option ℤ
  | _, z, [] => some z
  | .nil, _, _ :: _ => none
  | .node m child _, z, 0 :: tail => planeAddressLabel child (z + (m.val : ℤ) - 1) tail
  | .node _ _ siblings, z, (k+1) :: tail => planeAddressLabel siblings z (k :: tail)

@[simp] theorem planeAddressLabel_nil (t : BinaryTree (Fin 3)) (z : ℤ) :
    planeAddressLabel t z [] = some z := by cases t <;> rfl

structure SpatialPlaneContourVisit where
  visit : PlaneContourVisit
  sourceLabel : ℤ
  targetLabel : ℤ

namespace SpatialPlaneContourVisit

def mapAddress (f : PlaneAddress → PlaneAddress) (e : SpatialPlaneContourVisit) :
    SpatialPlaneContourVisit := ⟨e.visit.mapAddress f,e.sourceLabel,e.targetLabel⟩

end SpatialPlaneContourVisit

/-- The actual contour with its cumulative spatial labels. The root
label is passed to all siblings of its first child. -/
def originalPlaneSpatialContour : BinaryTree (Fin 3) → ℤ → List SpatialPlaneContourVisit
  | .nil, _ => []
  | .node m child siblings, z =>
      let next := z + (m.val : ℤ) - 1
      [⟨⟨[],[0],U⟩,z,next⟩] ++
        (originalPlaneSpatialContour child next).map (SpatialPlaneContourVisit.mapAddress (0 :: ·)) ++
        [⟨⟨[0],[],D⟩,next,z⟩] ++
        (originalPlaneSpatialContour siblings z).map (SpatialPlaneContourVisit.mapAddress nextSiblingAddress)

/-- Retain the increment of an actual first visit across an edge. -/
def originalPlaneUpIncrement (e : SpatialPlaneContourVisit) : Option ℤ :=
  match e.visit.step with
  | U => some (e.targetLabel - e.sourceLabel)
  | D => none

/-- The increments read on the actual first visits are the supplied
marks, in exactly their original signed order. -/
theorem originalPlaneSpatialContour_upIncrements (t : BinaryTree (Fin 3)) (z : ℤ) :
    (originalPlaneSpatialContour t z).filterMap originalPlaneUpIncrement =
      (planeMarkOrder t).map (fun m => (m.val : ℤ) - 1) := by
  induction t generalizing z with
  | nil => rfl
  | node m l r ihl ihr =>
    have hmap (f : PlaneAddress → PlaneAddress) : originalPlaneUpIncrement ∘
        SpatialPlaneContourVisit.mapAddress f = originalPlaneUpIncrement := rfl
    have hd : z + (m.val : ℤ) - 1 - z = (m.val : ℤ) - 1 := by omega
    simp only [originalPlaneSpatialContour,List.filterMap_append,List.filterMap_map,hmap,ihl,ihr]
    simp [originalPlaneUpIncrement,planeMarkOrder,hd,List.append_assoc]

/-- The spatial readout uses the same ordered visits as the underlying contour. -/
theorem originalPlaneSpatialContour_forget (t : BinaryTree (Fin 3)) (z : ℤ) :
    (originalPlaneSpatialContour t z).map SpatialPlaneContourVisit.visit =
      planeContour (BinaryTree.map (fun _ => ()) t) := by
  induction t generalizing z with
  | nil => rfl
  | node m l r ihl ihr =>
    simp only [originalPlaneSpatialContour,BinaryTree.map,planeContour,List.map_append,List.map_map,
      List.map_cons,List.map_nil]
    have hmap (f : PlaneAddress → PlaneAddress) :
        SpatialPlaneContourVisit.visit ∘ SpatialPlaneContourVisit.mapAddress f =
          PlaneContourVisit.mapAddress f ∘ SpatialPlaneContourVisit.visit := rfl
    simp only [hmap,←List.map_map,ihl,ihr]

private theorem planeAddressLabel_nextSibling (m : Fin 3) (child siblings : BinaryTree (Fin 3))
    (z : ℤ) (p : PlaneAddress) :
    planeAddressLabel (.node m child siblings) z (nextSiblingAddress p) =
      planeAddressLabel siblings z p := by
  cases p with
  | nil => simp [nextSiblingAddress]
  | cons k p => rfl

/-- Each visit's labels are the actual labels of its endpoint addresses.
Every return to an address therefore reads the same integer label. -/
theorem originalPlaneSpatialContour_address_labels (t : BinaryTree (Fin 3)) (z : ℤ)
    (e : SpatialPlaneContourVisit) (he : e ∈ originalPlaneSpatialContour t z) :
    planeAddressLabel t z e.visit.source = some e.sourceLabel ∧
      planeAddressLabel t z e.visit.target = some e.targetLabel := by
  induction t generalizing z e with
  | nil => simp [originalPlaneSpatialContour] at he
  | node m l r ihl ihr =>
    simp only [originalPlaneSpatialContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at he
    rcases he with ((rfl | ⟨v,hv,rfl⟩) | rfl) | ⟨v,hv,rfl⟩
    · simp [planeAddressLabel]
    · exact ihl _ v hv
    · simp [planeAddressLabel]
    · simpa only [SpatialPlaneContourVisit.mapAddress,PlaneContourVisit.mapAddress,planeAddressLabel_nextSibling]
        using ihr z v hv

/-- The labelled contour has the original increment bound on every edge. -/
theorem originalPlaneSpatialContour_increment_bound (t : BinaryTree (Fin 3)) (z : ℤ)
    (e : SpatialPlaneContourVisit) (he : e ∈ originalPlaneSpatialContour t z) :
    |e.targetLabel - e.sourceLabel| ≤ 1 := by
  induction t generalizing z e with
  | nil => simp [originalPlaneSpatialContour] at he
  | node m l r ihl ihr =>
    simp only [originalPlaneSpatialContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at he
    have hm : (m.val : ℤ) < 3 := by exact_mod_cast m.isLt
    rcases he with ((rfl | ⟨v,hv,rfl⟩) | rfl) | ⟨v,hv,rfl⟩
    · change |z + (m.val : ℤ) - 1 - z| ≤ 1
      rw [abs_le]
      omega
    · exact ihl _ v hv
    · change |z - (z + (m.val : ℤ) - 1)| ≤ 1
      rw [abs_le]
      omega
    · exact ihr _ v hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
