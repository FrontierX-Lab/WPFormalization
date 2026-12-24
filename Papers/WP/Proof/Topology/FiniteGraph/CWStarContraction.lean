import Papers.WP.Proof.Topology.FiniteGraph.CWStarPieces
import Papers.WP.Proof.Topology.FiniteGraph.FiniteClosedCover
import Mathlib.Topology.Homotopy.Contractible

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

def shrink (t u : unitInterval) : unitInterval :=
  ⟨(1-t.val)*u.val,⟨mul_nonneg (by linarith [t.property.2]) u.property.1,
    by nlinarith [t.property.1,u.property.1,u.property.2,mul_nonneg t.property.1 u.property.1]⟩⟩

lemma shrink_lt_one (t u : unitInterval) (hu : u < 1) : shrink t u < 1 := by
  have hu' : u.val < 1 := hu
  change (1-t.val)*u.val < 1
  nlinarith [mul_nonneg t.property.1 u.property.1]

@[simp] lemma shrink_zero (u : unitInterval) : shrink 0 u = u := by ext; simp [shrink]
@[simp] lemma shrink_one (u : unitInterval) : shrink 1 u = 0 := by ext; simp [shrink]
@[simp] lemma shrink_right_zero (t : unitInterval) : shrink t 0 = 0 := by ext; simp [shrink]

@[fun_prop] lemma continuous_shrink : Continuous (fun p : unitInterval × unitInterval => shrink p.1 p.2) := by
  unfold shrink
  fun_prop

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

def starCenter (v : Vertex (X := X)) : vertexStar v := ⟨vertexPoint v,vertexPoint_mem_star v⟩

def starPieceParameter {v : Vertex (X := X)} (a : IncidentArm v)
    (p : starPiece v (some a)) : unitInterval :=
  (armHomeomorph a.val.1 a.val.2).symm ⟨p.val.2.val,p.property⟩

lemma starPieceParameter_map {v : Vertex (X := X)} (a : IncidentArm v)
    (p : starPiece v (some a)) :
    armMap a.val.1 a.val.2 (starPieceParameter a p) = p.val.2.val := by
  exact congrArg (fun z : armImage a.val.1 a.val.2 => z.val)
    ((armHomeomorph a.val.1 a.val.2).apply_symm_apply ⟨p.val.2.val,p.property⟩)

lemma starPieceParameter_lt_one {v : Vertex (X := X)} (a : IncidentArm v)
    (p : starPiece v (some a)) : starPieceParameter a p < 1 := by
  apply (armMap_mem_own_star_iff a.val _).mp
  rw [starPieceParameter_map]
  simpa only [a.property] using p.val.2.property

@[fun_prop] lemma continuous_starPieceParameter {v : Vertex (X := X)} (a : IncidentArm v) :
    Continuous (starPieceParameter a) := by
  unfold starPieceParameter
  fun_prop

def starArmContraction {v : Vertex (X := X)} (a : IncidentArm v) :
    C(starPiece v (some a), vertexStar v) where
  toFun p := ⟨armMap a.val.1 a.val.2 (shrink p.val.1 (starPieceParameter a p)),by
    have h := (armMap_mem_own_star_iff a.val _).mpr
      (shrink_lt_one p.val.1 _ (starPieceParameter_lt_one a p))
    simpa only [a.property] using h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

def starPieceContraction (v : Vertex (X := X)) (i : Option (IncidentArm v)) :
    C(starPiece v i, vertexStar v) :=
  match i with
  | none => ContinuousMap.const _ (starCenter v)
  | some a => starArmContraction a

lemma starPieceContraction_center {v : Vertex (X := X)} (i : Option (IncidentArm v))
    (p : starPiece v i) (hp : p.val.2.val = vertexPoint v) :
    starPieceContraction v i p = starCenter v := by
  cases i with
  | none => rfl
  | some a =>
    have hu : starPieceParameter a p = 0 := by
      apply armMap_injective a.val.1 a.val.2
      rw [starPieceParameter_map,armMap_zero,a.property]
      exact hp
    apply Subtype.ext
    change armMap a.val.1 a.val.2 (shrink p.val.1 (starPieceParameter a p)) = vertexPoint v
    rw [hu,shrink_right_zero,armMap_zero,a.property]

lemma starPieceContraction_agree (v : Vertex (X := X))
    (i j : Option (IncidentArm v)) (p : unitInterval × vertexStar v)
    (hi : p ∈ starPiece v i) (hj : p ∈ starPiece v j) :
    starPieceContraction v i ⟨p,hi⟩ = starPieceContraction v j ⟨p,hj⟩ := by
  by_cases he : i = j
  · subst j
    rfl
  · have hp := starPieces_intersection he hi hj
    rw [starPieceContraction_center i _ hp,starPieceContraction_center j _ hp]

lemma starPieceContraction_zero (v : Vertex (X := X)) (i : Option (IncidentArm v))
    (x : vertexStar v) (hx : (0,x) ∈ starPiece v i) :
    starPieceContraction v i ⟨(0,x),hx⟩ = x := by
  cases i with
  | none => exact Subtype.ext hx.symm
  | some a =>
    apply Subtype.ext
    change armMap a.val.1 a.val.2 (shrink 0 (starPieceParameter a ⟨(0,x),hx⟩)) = x.val
    rw [shrink_zero]
    exact starPieceParameter_map a _

lemma starPieceContraction_one (v : Vertex (X := X)) (i : Option (IncidentArm v))
    (x : vertexStar v) (hx : (1,x) ∈ starPiece v i) :
    starPieceContraction v i ⟨(1,x),hx⟩ = starCenter v := by
  cases i with
  | none => rfl
  | some a =>
    apply Subtype.ext
    change armMap a.val.1 a.val.2 (shrink 1 (starPieceParameter a ⟨(1,x),hx⟩)) = vertexPoint v
    rw [shrink_one,armMap_zero,a.property]

/-- A genuine contraction of each actual finite CW vertex star, obtained by
shrinking all incident half edges compatibly and gluing on a finite closed cover. -/
theorem contractible_vertexStar [CWComplex.Finite (univ : Set X)]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (v : Vertex (X := X)) :
    ContractibleSpace (vertexStar v) := by
  letI : _root_.Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  let hc := starPieces_cover hhigh v
  let H := FiniteClosedCover.glue (starPiece v) (starPiece_isClosed v) hc
    (starPieceContraction v) (starPieceContraction_agree v)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨starCenter v,⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨i,hi⟩ := (iUnion_eq_univ_iff.mp hc) (0,x)
    exact (FiniteClosedCover.glue_coe (starPiece v) (starPiece_isClosed v) hc
      (starPieceContraction v) (starPieceContraction_agree v) i ⟨(0,x),hi⟩).trans
      (starPieceContraction_zero v i x hi)
  · intro x
    obtain ⟨i,hi⟩ := (iUnion_eq_univ_iff.mp hc) (1,x)
    exact (FiniteClosedCover.glue_coe (starPiece v) (starPiece_isClosed v) hc
      (starPieceContraction v) (starPieceContraction_agree v) i ⟨(1,x),hi⟩).trans
      (starPieceContraction_one v i x hi)

end WP.Topology.FiniteGraphPI1
