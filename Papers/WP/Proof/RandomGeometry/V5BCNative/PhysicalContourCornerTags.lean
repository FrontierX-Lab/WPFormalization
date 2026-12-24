import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeWindows
import Mathlib.Data.List.Chain

/-! The exact marked endpoint of every original directed red visit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The implicit old root is `none`, a folded leaf has no corner
number, and a genuine cubic retains its actual numbered ideal corner. -/
abbrev ContourCornerTag := Option (List Bool × Option (Fin 3))

/-- Parent address, with the implicit old root at `none`. -/
def tagParent : List Bool → Option (List Bool)
  | [] => none
  | a :: p => some ((a::p).dropLast)

/-- Side index at the parent of an original incoming edge. -/
def tagParentSide (p : List Bool) : Fin 3 :=
  match p.getLast? with
  | some true => 2
  | some false => 1
  | none => 0

/-- Retain the corner number exactly at genuine cubic addresses. -/
def contourCornerTag (T : AngleTree) (p : Option (List Bool)) (j : Fin 3) : ContourCornerTag :=
  p.map (fun p => (p,match treeAfter T p with
    | some (.node _ _ _) => some j
    | _ => none))

/-- The start marker uses the parent corner following its outgoing side
on entry, and actual child corner one on return. -/
def contourVisitStartTag (T : AngleTree) (q : List Bool × Bool) : ContourCornerTag :=
  if q.2 then contourCornerTag T (tagParent q.1) (tagParentSide q.1+1)
  else contourCornerTag T (some q.1) 1

/-- The end marker uses actual child corner zero on entry, and its
parent side's corner on return. -/
def contourVisitEndTag (T : AngleTree) (q : List Bool × Bool) : ContourCornerTag :=
  if q.2 then contourCornerTag T (some q.1) 0
  else contourCornerTag T (tagParent q.1) (tagParentSide q.1)

private def prependTag (b : Bool) : ContourCornerTag → ContourCornerTag :=
  Option.map (fun (p,j) => (b::p,j))

private theorem contourCornerTag_prefix (ab : ℝ × ℝ) (L R : AngleTree) (b : Bool)
    (p : List Bool) (j : Fin 3) :
    contourCornerTag (.node ab L R) (some (b::p)) j =
      prependTag b (contourCornerTag (if b then R else L) (some p) j) := by
  cases b <;> rfl

private theorem tagParentSide_prefix (b a : Bool) (p : List Bool) :
    tagParentSide (b::a::p) = tagParentSide (a::p) := by
  simp [tagParentSide, List.getLast?_cons_of_ne_nil]

private theorem contourVisitStartTag_prefix (ab : ℝ × ℝ) (L R : AngleTree) (b : Bool)
    (q : List Bool × Bool) (hn : contourVisitStartTag (if b then R else L) q ≠ none) :
    contourVisitStartTag (.node ab L R) (b::q.1,q.2) =
      prependTag b (contourVisitStartTag (if b then R else L) q) := by
  rcases q with ⟨p,d⟩
  cases d
  · simpa only [contourVisitStartTag,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false] using
      contourCornerTag_prefix ab L R b p 1
  · cases p with
    | nil => exact (hn rfl).elim
    | cons a p =>
      simpa only [contourVisitStartTag,Prod.fst,Prod.snd,ite_true,tagParentSide_prefix,
        tagParent, List.dropLast_cons_cons] using
        contourCornerTag_prefix ab L R b ((a::p).dropLast) (tagParentSide (a::p)+1)

private theorem contourVisitEndTag_prefix (ab : ℝ × ℝ) (L R : AngleTree) (b : Bool)
    (q : List Bool × Bool) (hn : contourVisitEndTag (if b then R else L) q ≠ none) :
    contourVisitEndTag (.node ab L R) (b::q.1,q.2) =
      prependTag b (contourVisitEndTag (if b then R else L) q) := by
  rcases q with ⟨p,d⟩
  cases d
  · cases p with
    | nil => exact (hn rfl).elim
    | cons a p =>
      simpa only [contourVisitEndTag,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false,
        tagParentSide_prefix, tagParent, List.dropLast_cons_cons] using
        contourCornerTag_prefix ab L R b ((a::p).dropLast) (tagParentSide (a::p))
  · simpa only [contourVisitEndTag,Prod.fst,Prod.snd,ite_true] using
      contourCornerTag_prefix ab L R b p 0

private def sameInternalCorner (T : AngleTree) (q r : List Bool × Bool) : Prop :=
  contourVisitEndTag T q = contourVisitStartTag T r ∧ contourVisitEndTag T q ≠ none

private theorem sameInternalCorner_prefix (ab : ℝ × ℝ) (L R : AngleTree) (b : Bool)
    {q r : List Bool × Bool} (h : sameInternalCorner (if b then R else L) q r) :
    sameInternalCorner (.node ab L R) (b::q.1,q.2) (b::r.1,r.2) := by
  have he := contourVisitEndTag_prefix ab L R b q h.2
  have hr := contourVisitStartTag_prefix ab L R b r (h.1 ▸ h.2)
  change contourVisitEndTag (.node ab L R) (b::q.1,q.2) =
      contourVisitStartTag (.node ab L R) (b::r.1,r.2) ∧ _
  rw [he,hr,←h.1]
  exact ⟨rfl,fun hm => h.2 (Option.map_eq_none_iff.mp hm)⟩

private theorem contourOppositeVisits_internal_corner_chain (T : AngleTree) :
    (contourOppositeVisits T).IsChain (sameInternalCorner T) := by
  induction T with
  | nil =>
    apply List.isChain_cons_cons.mpr
    exact ⟨⟨rfl,by simp [contourVisitEndTag,contourCornerTag,tagParent]⟩,List.IsChain.singleton _⟩
  | node ab L R ihL ihR =>
    let T : AngleTree := .node ab L R
    let right := (contourOppositeVisits R).map (fun q => (true::q.1,q.2))
    let left := (contourOppositeVisits L).map (fun q => (false::q.1,q.2))
    have hr := List.isChain_map_of_isChain (fun (q : List Bool × Bool) => (true::q.1,q.2))
      (fun _ _ h => sameInternalCorner_prefix ab L R true h) ihR
    have hl := List.isChain_map_of_isChain (fun (q : List Bool × Bool) => (false::q.1,q.2))
      (fun _ _ h => sameInternalCorner_prefix ab L R false h) ihL
    have hr₀ : right.head? = some ([true],true) := by simp [right,(contourOppositeVisits_head_last R).1]
    have hr₁ : right.getLast? = some ([true],false) := by simp [right,(contourOppositeVisits_head_last R).2]
    have hl₀ : left.head? = some ([false],true) := by simp [left,(contourOppositeVisits_head_last L).1]
    have hl₁ : left.getLast? = some ([false],false) := by simp [left,(contourOppositeVisits_head_last L).2]
    have ha : ([([],true)] ++ right).IsChain (sameInternalCorner T) := by
      apply (List.IsChain.singleton _).append hr
      change ∀ x ∈ ([([],true)] : List (List Bool × Bool)).getLast?,
        ∀ y ∈ right.head?, sameInternalCorner T x y
      simp only [List.getLast?_singleton,hr₀,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      exact ⟨rfl,by simp [contourVisitEndTag,contourCornerTag,tagParent]⟩
    have hab : ([([],true)] ++ right ++ left).IsChain (sameInternalCorner T) := by
      apply ha.append hl
      change ∀ x ∈ ([([],true)] ++ right).getLast?, ∀ y ∈ left.head?, sameInternalCorner T x y
      simp only [List.getLast?_append,hr₁,Option.some_or,hl₀,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      exact ⟨rfl,by simp [contourVisitEndTag,contourCornerTag,tagParent]⟩
    change ([([],true)]++right++left++[([],false)]).IsChain (sameInternalCorner T)
    apply hab.append (List.IsChain.singleton _)
    simp only [List.getLast?_append,hl₁,Option.some_or,List.head?_singleton,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl
    exact ⟨rfl,by simp [contourVisitEndTag,contourCornerTag,tagParent]⟩

/-- Successive actual directed visits are joined at the same original
labelled corner, including the actual folded leaf marker. -/
theorem contourOppositeVisits_corner_chain (T : AngleTree) :
    (contourOppositeVisits T).IsChain (fun q r => contourVisitEndTag T q = contourVisitStartTag T r) :=
  (contourOppositeVisits_internal_corner_chain T).imp (fun _ _ h => h.1)

/-- Both exterior endpoints of the original right-first list have the
same implicit old-root marker. -/
theorem contourOppositeVisits_corner_exterior_endpoints (T : AngleTree) :
    ((contourOppositeVisits T).head?.map (contourVisitStartTag T) = some none) ∧
    ((contourOppositeVisits T).getLast?.map (contourVisitEndTag T) = some none) := by
  rw [(contourOppositeVisits_head_last T).1,(contourOppositeVisits_head_last T).2]
  exact ⟨rfl,rfl⟩

end WP.V5.Brownian.BC
