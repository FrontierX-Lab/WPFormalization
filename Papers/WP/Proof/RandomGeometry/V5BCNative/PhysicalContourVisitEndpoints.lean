import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitOrder
import Mathlib.Data.List.Chain

/-! The actual directed contour visits form a walk on original vertex labels. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private def contourVisitParent : List Bool → Option (List Bool)
  | [] => none
  | b :: p => some (List.dropLast (b :: p))

/-- The original vertex label at the start of a directed visit. The old
root label is `none`; all other labels are literal tree addresses. -/
def contourVisitStart (q : List Bool × Bool) : Option (List Bool) :=
  if q.2 then contourVisitParent q.1 else some q.1

/-- The original vertex label at the end of a directed visit. -/
def contourVisitEnd (q : List Bool × Bool) : Option (List Bool) :=
  if q.2 then some q.1 else contourVisitParent q.1

/-- Two consecutive visits coincide at their shared original vertex. -/
def contourVisitsJoin (q r : List Bool × Bool) : Prop := contourVisitEnd q = contourVisitStart r

private def prefixContourVertex (b : Bool) : Option (List Bool) → Option (List Bool)
  | none => some []
  | some p => some (b :: p)

private theorem contourVisitParent_cons (b : Bool) (p : List Bool) :
    contourVisitParent (b :: p) = prefixContourVertex b (contourVisitParent p) := by
  cases p <;> rfl

private theorem contourVisitsJoin_prefix (b : Bool) {q r : List Bool × Bool}
    (h : contourVisitsJoin q r) : contourVisitsJoin (b :: q.1, q.2) (b :: r.1, r.2) := by
  have hEnd : contourVisitEnd (b :: q.1,q.2) = prefixContourVertex b (contourVisitEnd q) := by
    rcases q with ⟨p,d⟩
    cases d <;> simp [contourVisitEnd,contourVisitParent_cons,prefixContourVertex]
  have hStart : contourVisitStart (b :: r.1,r.2) = prefixContourVertex b (contourVisitStart r) := by
    rcases r with ⟨p,d⟩
    cases d <;> simp [contourVisitStart,contourVisitParent_cons,prefixContourVertex]
  change contourVisitEnd (b :: q.1,q.2) = contourVisitStart (b :: r.1,r.2)
  rw [hEnd,hStart,h]

/-- Join the two actual children between the two directed visits of
their common incoming edge. Either sibling order is allowed. -/
theorem contour_visits_node_isChain (b c : Bool) (L R : List (List Bool × Bool))
    (hL : L.IsChain contourVisitsJoin) (hR : R.IsChain contourVisitsJoin)
    (hLn : L.head? = some ([],true)) (hLx : L.getLast? = some ([],false))
    (hRn : R.head? = some ([],true)) (hRx : R.getLast? = some ([],false)) :
    ([([],true)] ++ L.map (fun (q : List Bool × Bool) => (b :: q.1,q.2)) ++ R.map (fun (q : List Bool × Bool) => (c :: q.1,q.2)) ++
      [([],false)]).IsChain contourVisitsJoin := by
  let bl := L.map (fun q => (b :: q.1,q.2))
  let cr := R.map (fun q => (c :: q.1,q.2))
  have hbl := List.isChain_map_of_isChain (fun (q : List Bool × Bool) => (b :: q.1,q.2))
    (fun _ _ => contourVisitsJoin_prefix b) hL
  have hcr := List.isChain_map_of_isChain (fun (q : List Bool × Bool) => (c :: q.1,q.2))
    (fun _ _ => contourVisitsJoin_prefix c) hR
  have hbln : bl.head? = some ([b],true) := by simp [bl,hLn]
  have hblx : bl.getLast? = some ([b],false) := by simp [bl,hLx]
  have hcrn : cr.head? = some ([c],true) := by simp [cr,hRn]
  have hcrx : cr.getLast? = some ([c],false) := by simp [cr,hRx]
  have ha : ([([],true)] ++ bl).IsChain contourVisitsJoin := by
    apply (List.IsChain.singleton _).append hbl
    change ∀ x ∈ ([([],true)] : List (List Bool × Bool)).getLast?,
      ∀ y ∈ bl.head?, contourVisitsJoin x y
    simp only [List.getLast?_singleton,hbln,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl
    rfl
  have hab : ([([],true)] ++ bl ++ cr).IsChain contourVisitsJoin := by
    apply ha.append hcr
    change ∀ x ∈ ([([],true)] ++ bl).getLast?, ∀ y ∈ cr.head?, contourVisitsJoin x y
    simp only [List.getLast?_append,hblx,Option.some_or,hcrn,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl
    rfl
  apply hab.append (List.IsChain.singleton _)
  simp only [List.getLast?_append,hcrx,Option.some_or,List.head?_singleton,Option.mem_def,Option.some.injEq]
  rintro _ rfl _ rfl
  rfl

/-- The original contour starts at the old root and, after visiting every
edge in both directions, returns to the same old root. -/
theorem contourEdgeVisits_head_last (T : AngleTree) :
    (contourEdgeVisits T).head? = some ([],true) ∧
    (contourEdgeVisits T).getLast? = some ([],false) := by
  cases T with
  | nil => exact ⟨rfl,rfl⟩
  | node _ _ _ =>
    exact ⟨rfl, by simp only [contourEdgeVisits,List.getLast?_append,List.getLast?_singleton,Option.some_or]⟩

/-- The literal ordinary directed visits form one walk. -/
theorem contourEdgeVisits_isChain (T : AngleTree) : (contourEdgeVisits T).IsChain contourVisitsJoin := by
  induction T with
  | nil => simp [contourEdgeVisits,contourVisitsJoin,contourVisitStart,contourVisitEnd]
  | node _ L R ihL ihR =>
    exact contour_visits_node_isChain false true _ _ ihL ihR (contourEdgeVisits_head_last L).1
      (contourEdgeVisits_head_last L).2 (contourEdgeVisits_head_last R).1 (contourEdgeVisits_head_last R).2

/-- The directed edge endpoints are the same for both directions. -/
theorem contour_visit_endpoints_of_same_address {q r : List Bool × Bool} (h : q.1 = r.1) :
    contourVisitEnd q = contourVisitStart r ∨ contourVisitEnd q = contourVisitEnd r := by
  rcases q with ⟨p,b⟩
  rcases r with ⟨p',c⟩
  change p = p' at h
  subst p'
  cases b <;> cases c <;> simp [contourVisitStart,contourVisitEnd]

end WP.V5.Brownian.BC
