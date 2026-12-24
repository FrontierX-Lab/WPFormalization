import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedLeafLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace

/-! The literal trace of the decoded strict BC tree visits exactly the
original physical fan, preserving the angle pair at each address. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.ComponentPruning

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

private theorem original_rooted_trace_from (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S) (root : Null)
    (c : Code) (p : List Bool) :
    let B := actualOriginRootedAngleBranch S i hn hf hArea h root
    let step := actualOriginRootedPhysicalStep S i hn hf hArea h root
    ∀ (v : Cell) (L : ℝ),
      (traceFrom c (.finite (B v),L) p).map Prod.fst =
        (p.foldl (fun q b => q.bind (step b)) (some v)).map (fun w => TraceState.finite (B w)) := by
  intro B step
  have hLeaf (t : Null) : B (.inr t) = .nil := by
    change (actualOriginRootedPhysicalBranch S i hn hf hArea h root (.inr t)).map _ = _
    rw [actual_origin_rooted_physical_branch_leaf]
    rfl
  have hNode (t : ActualOriginPositiveFanCell S i) :
      let k := actualOriginParentSide S i hn hf hArea h root t
      let q := actualOriginPositiveNeighbor S i hf h t
      B (.inl t) = .node (actualOriginPositiveCellAngles S i t k)
        (B (q (k+1))) (B (q (k+2))) := by
    intro k q
    change (actualOriginRootedPhysicalBranch S i hn hf hArea h root (.inl t)).map _ = _
    rw [actual_origin_rooted_physical_branch_node]
    rfl
  induction p with
  | nil => intro v L; rfl
  | cons b p ih =>
    intro v L
    rcases v with t | t
    · let k := actualOriginParentSide S i hn hf hArea h root t
      let q := actualOriginPositiveNeighbor S i hf h t
      let ab := actualOriginPositiveCellAngles S i t k
      have hAt : B (.inl t) = .node ab (B (q (k+1))) (B (q (k+2))) := hNode t
      rw [hAt]
      cases b
      · exact ih (q (k+1)) (L + leftLabelIncrement ab.1 ab.2)
      · exact ih (q (k+2)) (L + rightLabelIncrement ab.1 ab.2)
    · rw [hLeaf]
      simp only [traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none]
      change (p.foldl _ none).map Prod.fst = (p.foldl _ none).map _
      rw [List.foldl_fixed' (fun _ => rfl),List.foldl_fixed' (fun _ => rfl)]
      rfl

/-- The trace of the actual decoded tree has precisely the original
physical angle subtree at each successful address. -/
theorem actual_origin_decoded_trace_physical_address
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (p : List Bool) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let B := actualOriginRootedAngleBranch S i hn hf hArea h root
    (trace (.inl t.val) p).map Prod.fst =
      (actualOriginRootedPhysicalAddress S i hn hf hArea h root p).map
        (fun w => TraceState.finite (B w)) := by
  intro t B
  let head := actualOriginRootedHeadCell S i hf h root
  change (trace (.inl (packAngleTree (B head))) p).map Prod.fst = _
  rw [←List.nil_append p,trace_append _ [] p _ (trace_pack_nil (B head)),List.nil_append]
  exact original_rooted_trace_from S i hn hf hArea h root (.inl t.val) p head 0

/-- The decoded strict BC address carrier and the actual physical cells
have identical finite validity tests. -/
theorem actual_origin_decoded_valid_address_iff_physical
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (p : List Bool) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    ValidAddress (.inl t.val) p ↔
      ∃ v, actualOriginRootedPhysicalAddress S i hn hf hArea h root p = some v := by
  intro t
  have hE := actual_origin_decoded_trace_physical_address S i hn hf hArea h root p
  change (trace (.inl t.val) p).map Prod.fst =
    (actualOriginRootedPhysicalAddress S i hn hf hArea h root p).map _ at hE
  unfold ValidAddress
  cases ht : trace (.inl t.val) p <;>
    cases ha : actualOriginRootedPhysicalAddress S i hn hf hArea h root p <;>
    simp_all

/-- The actual finite BC address, including the implicit root, is in
canonical bijection with all original physical quotient cells. -/
def actualOriginDecodedVertexEquiv
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    Vertex (.inl t.val) ≃ Cell := by
  intro t
  let R : Cell := .inr root
  let c : Code := .inl t.val
  let A := actualOriginRootedPhysicalAddress S i hn hf hArea h root
  have hExists (p : List Bool) (hp : ValidAddress c p) : ∃ v, A p = some v :=
    (actual_origin_decoded_valid_address_iff_physical S i hn hf hArea h root p).mp hp
  let F (v : Vertex c) : Cell :=
    match v with
    | ⟨none,_⟩ => R
    | ⟨some p,hp⟩ => (hExists p hp).choose
  have hAddr (p : List Bool) (hp : ValidAddress c p) :
      A p = some (F (addressVertex c p hp)) := (hExists p hp).choose_spec
  have hNe {p : List Bool} {u : Cell} (hU : A p = some u) : u ≠ R := by
    apply (actual_origin_rooted_address_exists_unique S i hn hf hArea h root u).mp
    exact ⟨p,hU,fun q hq =>
      actual_origin_rooted_address_injective S i hn hf hArea h root q p u hq hU⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨p,hp⟩ ⟨q,hq⟩ he
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q =>
        exact (hNe (hAddr q hq) he.symm).elim
    | some p =>
      cases q with
      | none => exact (hNe (hAddr p hp) he).elim
      | some q =>
        apply Subtype.ext
        have hq' : A q = some (F (addressVertex c p hp)) := he ▸ hAddr q hq
        exact congrArg some (actual_origin_rooted_address_injective S i hn hf hArea h root
          p q (F (addressVertex c p hp)) (hAddr p hp) hq')
  · intro v
    by_cases hv : v = R
    · exact ⟨rootVertex c,hv.symm⟩
    · obtain ⟨p,hp,_⟩ :=
        (actual_origin_rooted_address_exists_unique S i hn hf hArea h root v).mpr hv
      have hs := (actual_origin_decoded_valid_address_iff_physical S i hn hf hArea h root p).mpr
        ⟨v,hp⟩
      exact ⟨addressVertex c p hs,Option.some.inj ((hAddr p hs).symm.trans hp)⟩

/-- The implicit BC root is the prescribed original retained triangle. -/
theorem actual_origin_decoded_vertex_equiv_root
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    actualOriginDecodedVertexEquiv S i hn hf hArea h root (rootVertex (.inl t.val)) =
      (.inr root : Cell) := rfl

/-- A finite address in the decoded carrier returns its actual physical triangle. -/
theorem actual_origin_decoded_vertex_equiv_address
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (p : List Bool) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    ∀ hp : ValidAddress (.inl t.val) p,
      actualOriginRootedPhysicalAddress S i hn hf hArea h root p =
        some (actualOriginDecodedVertexEquiv S i hn hf hArea h root
          (addressVertex (.inl t.val) p hp)) := by
  intro t hp
  exact ((actual_origin_decoded_valid_address_iff_physical S i hn hf hArea h root p).mp
    hp).choose_spec

/-- The actual incoming original side label used at each decoded triangle. -/
def actualOriginDecodedIncomingSide (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) : Cell → Fin 3
  | .inl p => actualOriginParentSide S i hn hf hArea h root p
  | .inr _ => 0

/-- The angle pair assigned by the literal BC trace is the original physical
angle pair in the actual incoming chart. Folded triangles carry no pair. -/
theorem actual_origin_decoded_vertex_angles_eq_physical
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    ∀ v : Vertex (.inl t.val), vertexAngles (.inl t.val) v =
      match actualOriginDecodedVertexEquiv S i hn hf hArea h root v with
      | .inl u => some (actualOriginPositiveCellAngles S i u
          (actualOriginParentSide S i hn hf hArea h root u))
      | .inr _ => none := by
  intro t v
  let c : Code := .inl t.val
  let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
  let B := actualOriginRootedAngleBranch S i hn hf hArea h root
  rcases v with ⟨p,hp⟩
  cases p with
  | none => rfl
  | some p =>
    let v := addressVertex c p hp
    have he := actual_origin_decoded_trace_physical_address S i hn hf hArea h root p
    change (trace c p).map Prod.fst =
      (actualOriginRootedPhysicalAddress S i hn hf hArea h root p).map
        (fun w => TraceState.finite (B w)) at he
    have hAddr : actualOriginRootedPhysicalAddress S i hn hf hArea h root p = some (E v) :=
      actual_origin_decoded_vertex_equiv_address S i hn hf hArea h root p hp
    rw [hAddr] at he
    change vertexAngles c v = _
    cases ht : trace c p with
    | none => rw [ht] at he; contradiction
    | some w =>
      rw [ht] at he
      have hw : w.1 = TraceState.finite (B (E v)) := Option.some.inj he
      change (trace c p).bind (fun x => nodeAngles c x.1) = _
      rw [ht,Option.bind_some,hw]
      change nodeAngles c (.finite (B (E v))) =
        match E v with
        | .inl u => some (actualOriginPositiveCellAngles S i u
            (actualOriginParentSide S i hn hf hArea h root u))
        | .inr _ => none
      cases hU : E v with
      | inl u =>
        change nodeAngles c (.finite
          ((actualOriginRootedPhysicalBranch S i hn hf hArea h root (.inl u)).map _)) = _
        rw [actual_origin_rooted_physical_branch_node]
        rfl
      | inr u =>
        change nodeAngles c (.finite
          ((actualOriginRootedPhysicalBranch S i hn hf hArea h root (.inr u)).map _)) = _
        rw [actual_origin_rooted_physical_branch_leaf]
        rfl

end WP.V5.Brownian.BC
