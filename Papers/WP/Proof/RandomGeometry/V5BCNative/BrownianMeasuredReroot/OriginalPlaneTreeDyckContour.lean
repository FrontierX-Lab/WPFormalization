import Mathlib.Combinatorics.Enumerative.DyckWord

/-! The classical unrestricted rooted plane trees, read in the
left-child/right-sibling convention, give their actual depth-first
ordered contour and its Dyck word. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

/-- The two binary branches encode the first child's children and the
remaining siblings. An empty forest is the root without children. -/
abbrev PlaneForest := BinaryTree Unit

/-- An address records successive ordered child indices. -/
abbrev PlaneAddress := List ℕ

structure PlaneContourVisit where
  source : PlaneAddress
  target : PlaneAddress
  step : DyckStep
  deriving DecidableEq

namespace PlaneContourVisit

def mapAddress (f : PlaneAddress → PlaneAddress) (e : PlaneContourVisit) : PlaneContourVisit :=
  ⟨f e.source,f e.target,e.step⟩

def opposite (e : PlaneContourVisit) : PlaneContourVisit :=
  ⟨e.target,e.source,match e.step with | U => D | D => U⟩

theorem opposite_opposite (e : PlaneContourVisit) : e.opposite.opposite = e := by
  rcases e with ⟨a,b,dir⟩
  cases dir <;> rfl

theorem opposite_ne_self (e : PlaneContourVisit) : e.opposite ≠ e := by
  rcases e with ⟨a,b,dir⟩
  cases dir <;> intro h <;> have he := congrArg PlaneContourVisit.step h <;> simp [opposite] at he

theorem opposite_mapAddress (f : PlaneAddress → PlaneAddress) (e : PlaneContourVisit) :
    (e.mapAddress f).opposite = e.opposite.mapAddress f := rfl

end PlaneContourVisit

/-- Moving the remaining sibling forest one child to the right fixes
the root and increases the first coordinate of all nonroot addresses. -/
def nextSiblingAddress : PlaneAddress → PlaneAddress
  | [] => []
  | k :: path => (k + 1) :: path

/-- Original ordered traversal of the plane forest, starting at the
root and visiting every edge once in each direction. -/
def planeContour : PlaneForest → List PlaneContourVisit
  | .nil => []
  | .node _ child siblings =>
      [⟨[],[0],U⟩] ++ (planeContour child).map (PlaneContourVisit.mapAddress (0 :: ·)) ++
        [⟨[0],[],D⟩] ++
        (planeContour siblings).map (PlaneContourVisit.mapAddress nextSiblingAddress)

/-- Reading only the vertical steps gives the literal Dyck encoding
of the unrestricted plane tree. -/
theorem planeContour_steps (f : PlaneForest) :
    (planeContour f).map PlaneContourVisit.step = (DyckWord.ofTree f).toList := by
  induction f with
  | nil => rfl
  | node u l r ihl ihr =>
    simp only [planeContour,List.map_append,List.map_cons,List.map_nil,List.map_map]
    have hl : (PlaneContourVisit.step ∘ PlaneContourVisit.mapAddress (0 :: ·)) =
        PlaneContourVisit.step := rfl
    have hr : (PlaneContourVisit.step ∘ PlaneContourVisit.mapAddress nextSiblingAddress) =
        PlaneContourVisit.step := rfl
    rw [hl,hr,ihl,ihr]
    change [U] ++ (DyckWord.ofTree l).toList ++ [D] ++ (DyckWord.ofTree r).toList =
      ([U] ++ (DyckWord.ofTree l).toList ++ [D]) ++ (DyckWord.ofTree r).toList
    simp only [List.append_assoc]

/-- The contour attached to the original shape of semilength `n` has
duration exactly `2n`, with one upward and one downward visit per edge. -/
theorem planeContour_dyck_duration (w : DyckWord) :
    (planeContour w.toTree).length = 2 * w.semilength := by
  rw [←List.length_map (f := PlaneContourVisit.step),planeContour_steps,DyckWord.ofTree_toTree]
  exact w.two_mul_semilength_eq_length.symm

/-- A list of visits has its literal consecutive endpoints and its
specified first and last vertices. -/
def PlaneContourFromTo : List PlaneContourVisit → PlaneAddress → PlaneAddress → Prop
  | [], a, b => a = b
  | e :: es, a, b => a = e.source ∧ PlaneContourFromTo es e.target b

private theorem planeContourFromTo_append (l r : List PlaneContourVisit) (a b c : PlaneAddress)
    (hl : PlaneContourFromTo l a b) (hr : PlaneContourFromTo r b c) :
    PlaneContourFromTo (l ++ r) a c := by
  induction l generalizing a with
  | nil => exact (show a = b from hl).symm ▸ hr
  | cons e es ih =>
    exact ⟨hl.1,ih e.target hl.2⟩

private theorem planeContourFromTo_map
    (l : List PlaneContourVisit) (f : PlaneAddress → PlaneAddress)
    (a b : PlaneAddress) (h : PlaneContourFromTo l a b) :
    PlaneContourFromTo (l.map (PlaneContourVisit.mapAddress f)) (f a) (f b) := by
  induction l generalizing a with
  | nil => exact congrArg f h
  | cons e es ih => exact ⟨congrArg f h.1,ih e.target h.2⟩

/-- The original contour starts at the root, follows each consecutive
edge, and returns to the same root after the last child. -/
theorem planeContour_from_root_to_root (f : PlaneForest) :
    PlaneContourFromTo (planeContour f) [] [] := by
  induction f with
  | nil => rfl
  | node u l r ihl ihr =>
    have hl : PlaneContourFromTo
        ((planeContour l).map (PlaneContourVisit.mapAddress (0 :: ·))) [0] [0] :=
      planeContourFromTo_map _ (0 :: ·) [] [] ihl
    have hr : PlaneContourFromTo
        ((planeContour r).map (PlaneContourVisit.mapAddress nextSiblingAddress)) [] [] :=
      planeContourFromTo_map _ nextSiblingAddress [] [] ihr
    have hUp : PlaneContourFromTo [⟨[],[0],U⟩] [] [0] := ⟨rfl,rfl⟩
    have hDown : PlaneContourFromTo [⟨[0],[],D⟩] [0] [] := ⟨rfl,rfl⟩
    have hOut := planeContourFromTo_append _ _ _ _ _ hUp hl
    have hBack := planeContourFromTo_append _ _ _ _ _ hOut hDown
    exact planeContourFromTo_append _ _ _ _ _ hBack hr

private theorem contourFromTo_next_source (ds : List PlaneContourVisit) (a b : PlaneAddress)
    (h : PlaneContourFromTo ds a b) (i : ℕ) (hi : i + 1 < ds.length) :
    ds[i].target = ds[i+1].source := by
  induction ds generalizing a i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases ds with
      | nil => simp at hi
      | cons e es => exact h.2.1
    | succ i =>
      exact ih d.target h.2 i (by simpa using Nat.lt_of_succ_lt_succ hi)

private theorem contourFromTo_final_target (ds : List PlaneContourVisit) (a b : PlaneAddress)
    (h : PlaneContourFromTo ds a b) (i : ℕ) (hi : i + 1 = ds.length) :
    (ds[i]'(by omega)).target = b := by
  induction ds generalizing a i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases ds with
      | nil => exact h.2
      | cons e es => simp at hi
    | succ i => exact ih d.target h.2 i (by simpa using Nat.succ.inj hi)

/-- The next source in a closed contour is the end of the current
visit, including the turn back to the first visit at the root. -/
theorem planeContourFromTo_wrap_next (ds : List PlaneContourVisit) (a : PlaneAddress)
    (h : PlaneContourFromTo ds a a) (i : Fin ds.length) :
    (ds.get i).target = (ds.get ⟨(i.val + 1) % ds.length, Nat.mod_lt _ i.isLt.bot_lt⟩).source := by
  have hLe : i.val + 1 ≤ ds.length := i.isLt
  rcases lt_or_eq_of_le hLe with hv | hv
  · have hn : i.val + 1 < ds.length := hv
    simp only [List.get_eq_getElem,Nat.mod_eq_of_lt hn]
    exact contourFromTo_next_source ds a a h i.val hn
  · have hLast : i.val + 1 = ds.length := hv
    simp only [List.get_eq_getElem,hLast,Nat.mod_self]
    exact (contourFromTo_final_target ds a a h i.val hLast).trans (by
      cases ds with
      | nil => exact (Nat.not_lt_zero _ i.isLt).elim
      | cons d ds => exact h.1)

/-- The exact opposite visit is in the same ordered plane contour. -/
theorem planeContour_opposite_mem (f : PlaneForest) (e : PlaneContourVisit) (h : e ∈ planeContour f) :
    e.opposite ∈ planeContour f := by
  induction f generalizing e with
  | nil => simp [planeContour] at h
  | node u l r ihl ihr =>
    simp only [planeContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h ⊢
    rcases h with ((rfl | ⟨v,hv,rfl⟩) | rfl) | ⟨v,hv,rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inr
        ⟨v.opposite,ihl v hv,(PlaneContourVisit.opposite_mapAddress _ _).symm⟩))
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr ⟨v.opposite,ihr v hv,(PlaneContourVisit.opposite_mapAddress _ _).symm⟩

/-- The number of children of the root is the length of its sibling list. -/
def planeRootDegree : PlaneForest → ℕ
  | .nil => 0
  | .node _ _ siblings => planeRootDegree siblings + 1

/-- Number of visits departing the root in the original real contour. -/
theorem planeContour_departures_eq_rootDegree (f : PlaneForest) :
    ((planeContour f).filter (fun d => decide (d.source = []))).length = planeRootDegree f := by
  induction f with
  | nil => rfl
  | node u l r ihl ihr =>
    have hChild (ds : List PlaneContourVisit) :
        (ds.map (PlaneContourVisit.mapAddress (0 :: ·))).filter
          (fun e => decide (e.source = [])) = [] := by
      induction ds with
      | nil => rfl
      | cons e es ih => simp [PlaneContourVisit.mapAddress,ih]
    have hSibling (ds : List PlaneContourVisit) :
        (ds.map (PlaneContourVisit.mapAddress nextSiblingAddress)).filter
          (fun e => decide (e.source = [])) =
        (ds.filter (fun e => decide (e.source = []))).map
          (PlaneContourVisit.mapAddress nextSiblingAddress) := by
      induction ds with
      | nil => rfl
      | cons e es ih =>
        have h : (PlaneContourVisit.mapAddress nextSiblingAddress e).source = [] ↔
            e.source = [] := by
          change nextSiblingAddress e.source = [] ↔ _
          cases e.source <;> simp [nextSiblingAddress]
        by_cases he : e.source = [] <;> simp [List.map_cons,List.filter_cons,h,he,ih]
    simp [planeContour,planeRootDegree,List.filter_append,hChild,hSibling,ihr,Nat.add_comm]

/-- There are genuine plane contours for arbitrary root degrees. -/
theorem exists_planeContour_rootDegree (k : ℕ) : ∃ f : PlaneForest,
    ((planeContour f).filter (fun d => decide (d.source = []))).length = k := by
  let star : ℕ → PlaneForest := Nat.rec .nil (fun _ f => .node () .nil f)
  refine ⟨star k,?_⟩
  rw [planeContour_departures_eq_rootDegree]
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
