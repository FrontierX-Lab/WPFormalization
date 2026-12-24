import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CutLength

/-! Actual finite routes from the marked point to the incoming cut, in the
same physical finite triangles shared by all completions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open MeasureTheory

/-- A leg stays in one original triangle or joins its paired original side
midpoint to the same geometric point in the adjacent triangle. -/
def PatchMidpointStep (p : PatchShape) (x : Coordinates p.shape) (a b : PatchPoint p) : Prop :=
  a.1 = b.1 ∨ ∃ s t : Fin 3,
    indexedPaired p.shape (interiorEmbedding p a.1) s (interiorEmbedding p b.1) t ∧
    a.2 = sideMidpoint p x a.1 s ∧ b.2 = sideMidpoint p x b.1 t

private theorem midpointStep_glues (p : PatchShape) (x : Coordinates p.shape) (a b : PatchPoint p)
    (h : PatchMidpointStep p x a b) :
    a.1 = b.1 ∨
      GluePair (.inl ⟨p.shape,x⟩)
        (interiorGeometricVertex p x a.1,a.2) (interiorGeometricVertex p x b.1,b.2) ∨
      GluePair (.inl ⟨p.shape,x⟩)
        (interiorGeometricVertex p x b.1,b.2) (interiorGeometricVertex p x a.1,a.2) := by
  rcases h with h | ⟨s,t,hPair,hA,hB⟩
  · exact Or.inl h
  · let Ft : FiniteTree := ⟨p.shape,x⟩
    have hActual := (actual_Paired_indexed Ft _ _ _ _).mpr hPair
    have hSide (k : InteriorIndex p) (j : Fin 3) :
        sideMidpoint p x k j = triangleSide j
          (vertexCentre (.inl Ft) (interiorGeometricVertex p x k) j) := by
      rw [sideMidpoint,←actual_interior_centre]
    rw [hA,hB,hSide,hSide]
    rcases hActual with h' | h'
    · exact Or.inr (Or.inl (glue_centres _ _ _ _ _ h'))
    · exact Or.inr (Or.inr (glue_centres _ _ _ _ _ h'))

private def graphSide {p : PatchShape} {i j : InteriorIndex p}
    (h : (interiorGraph p).Adj i j) : Fin 3 × Fin 3 :=
  (Classical.choose h.2,Classical.choose (Classical.choose_spec h.2))

private theorem graphSide_midpoints {p : PatchShape} (x : Coordinates p.shape)
    {i j : InteriorIndex p} (h : (interiorGraph p).Adj i j) :
    PatchMidpointStep p x (i,sideMidpoint p x i (graphSide h).1)
      (j,sideMidpoint p x j (graphSide h).2) :=
  Or.inr ⟨(graphSide h).1,(graphSide h).2,
    Classical.choose_spec (Classical.choose_spec h.2),rfl,rfl⟩

private def patchWalkTail (p : PatchShape) (x : Coordinates p.shape) {i j : InteriorIndex p} :
    (interiorGraph p).Walk i j → List (PatchPoint p)
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ a b _ h w =>
      (a,sideMidpoint p x a (graphSide h).1) ::
        (b,sideMidpoint p x b (graphSide h).2) ::
        (b,referencePoint p x b) :: patchWalkTail p x w

private theorem isChain_patchWalk (p : PatchShape) (x : Coordinates p.shape) {i j : InteriorIndex p}
    (w : (interiorGraph p).Walk i j) :
    List.IsChain (PatchMidpointStep p x) ((i,referencePoint p x i) :: patchWalkTail p x w) := by
  induction w with
  | nil => simp [patchWalkTail]
  | cons h w ih =>
    simp only [patchWalkTail,List.isChain_cons_cons]
    exact ⟨Or.inl rfl,graphSide_midpoints x h,Or.inl rfl,ih⟩

private theorem getLast_patchWalk (p : PatchShape) (x : Coordinates p.shape) {i j : InteriorIndex p}
    (w : (interiorGraph p).Walk i j) :
    ((i,referencePoint p x i) :: patchWalkTail p x w).getLast (by simp) =
      (j,referencePoint p x j) := by
  induction w with
  | nil => simp [patchWalkTail]
  | cons h w ih =>
    simpa only [patchWalkTail,List.getLast_cons_cons] using ih

private theorem isChain_decorationRoute (p : PatchShape) (x : Coordinates p.shape)
    {i k : InteriorIndex p} (w : (interiorGraph p).Walk i k) (z y : Triangle) :
    List.IsChain (PatchMidpointStep p x)
      ((i,z)::(((i,referencePoint p x i)::patchWalkTail p x w)++[(k,y)])) := by
  let b : PatchPoint p := (i,referencePoint p x i)
  let tail := patchWalkTail p x w
  have hEnd : (b::tail).getLast? = some (k,referencePoint p x k) := by
    rw [List.getLast?_eq_some_getLast (by simp),getLast_patchWalk]
  change List.IsChain (PatchMidpointStep p x) ((i,z)::b::(tail++[(k,y)]))
  rw [List.isChain_cons_cons]
  refine ⟨Or.inl rfl,(List.IsChain.append (l₁ := b::tail) (l₂ := [(k,y)])
    (isChain_patchWalk p x w) (by simp) ?_)⟩
  intro u hu v hv
  rw [hEnd] at hu
  have h₁ : (k,referencePoint p x k) = u := by simpa using hu
  have h₂ : (k,y) = v := by simpa using hv
  exact Or.inl (show u.1 = v.1 from by rw [←h₁,←h₂])

private def routeCost (p : PatchShape) : List (PatchPoint p) → ℝ
  | a :: b :: tail => patchCharge p a b + routeCost p (b :: tail)
  | _ => 0

private theorem routeCost_walk_le (p : PatchShape) (x : Coordinates p.shape) {i j : InteriorIndex p}
    (w : (interiorGraph p).Walk i j) :
    routeCost p ((i,referencePoint p x i) :: patchWalkTail p x w) ≤
      (w.length : ℝ) * (2 * legSum p x) := by
  classical
  induction w with
  | nil => simp [patchWalkTail,routeCost]
  | @cons a b c h w ih =>
    have hne : a ≠ b := h.1
    rw [patchWalkTail,routeCost,routeCost,routeCost]
    simp only [patchCharge,hne,↓reduceIte,
      SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [ih,leg_le_sum p x a (graphSide h).1,leg_le_sum p x b (graphSide h).2,
      dist_comm (sideMidpoint p x b (graphSide h).2).val (referencePoint p x b).val]

private theorem routeCost_concat (p : PatchShape) (a b : PatchPoint p) (tail : List (PatchPoint p)) :
    routeCost p ((a :: tail) ++ [b]) =
      routeCost p (a :: tail) + patchCharge p ((a :: tail).getLast (by simp)) b := by
  induction tail generalizing a with
  | nil => simp [routeCost]
  | cons c tail ih =>
    simp only [List.cons_append,List.getLast_cons_cons,routeCost]
    rw [←List.cons_append,ih,add_assoc]

private theorem routeCost_finSum (p : PatchShape) (a : PatchPoint p) (tail : List (PatchPoint p)) :
    routeCost p (a :: tail) =
      ∑ i : Fin tail.length, patchCharge p ((a :: tail)[i.val]) ((a :: tail)[i.val+1]) := by
  induction tail generalizing a with
  | nil => simp [routeCost]
  | cons b tail ih =>
    change _ = ∑ i : Fin (tail.length+1), patchCharge p ((a :: b :: tail)[i.val])
      ((a :: b :: tail)[i.val+1]'(Nat.succ_lt_succ i.isLt))
    rw [routeCost,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ]
    exact congrArg (patchCharge p a b + ·) (ih b)

private theorem measurable_patchWalkCost (p : PatchShape) {i k : InteriorIndex p}
    (w : (interiorGraph p).Walk i k) :
    Measurable (fun x : Coordinates p.shape =>
      routeCost p ((i,referencePoint p x i) :: patchWalkTail p x w)) := by
  classical
  induction w with
  | nil => simpa only [patchWalkTail,routeCost] using (measurable_const : Measurable fun _ : Coordinates p.shape => (0:ℝ))
  | @cons i j k h w ih =>
    have h₁ := (measurable_referencePoint p i).dist (measurable_sideMidpoint p i (graphSide h).1)
    have h₂ := (measurable_sideMidpoint p j (graphSide h).2).dist (measurable_referencePoint p j)
    have hEq : (fun x : Coordinates p.shape =>
        routeCost p ((i,referencePoint p x i) :: patchWalkTail p x (SimpleGraph.Walk.cons h w))) =
        fun x => dist (referencePoint p x i) (sideMidpoint p x i (graphSide h).1) +
          dist (sideMidpoint p x j (graphSide h).2) (referencePoint p x j) +
          routeCost p ((j,referencePoint p x j) :: patchWalkTail p x w) := by
      funext x
      rw [patchWalkTail,routeCost,routeCost,routeCost]
      simp only [patchCharge,h.1,↓reduceIte,Subtype.dist_eq,zero_add,add_assoc]
    rw [hEq]
    exact (h₁.add h₂).add ih

private def selectedPatchWalk (p : PatchShape) {i k : InteriorIndex p}
    (h : (interiorGraph p).Reachable i k) : (interiorGraph p).Walk i k :=
  letI := Classical.typeDecidableEq (InteriorIndex p)
  (Classical.choice h).bypass

private theorem selectedPatchWalk_isPath (p : PatchShape) {i k : InteriorIndex p}
    (h : (interiorGraph p).Reachable i k) : (selectedPatchWalk p h).IsPath :=
  @SimpleGraph.Walk.bypass_isPath _ _ i k (Classical.typeDecidableEq (InteriorIndex p)) (Classical.choice h)

open Classical in
private def decorationWalkCost (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p)
    (z : Triangle) (j : BlackPort p) : ℝ :=
  let hp : 0 < associatedCount p := by
    let : Nonempty (InteriorIndex p) := ⟨i⟩
    exact Nat.card_pos
  let k := portInterior p hp j
  if hr : (interiorGraph p).Reachable i k then
    let w := selectedPatchWalk p hr
    routeCost p ((i,z)::(((i,referencePoint p x i)::patchWalkTail p x w)++
      [(k,portTrianglePoint p x hp j)]))
  else 0

/-- The exact sum of within-triangle geodesic lengths in the selected
finite route. The walk choice depends only on the shape and endpoint
triangle indices. All the geometric coordinates retain their original law. -/
def decorationRouteLength (d : MarkedPatchPort) : ℝ :=
  decorationWalkCost d.1 d.2.1 d.2.2.1.1 d.2.2.1.2.2 d.2.2.2

private theorem measurable_decorationWalkCost (p : PatchShape) (i : InteriorIndex p)
    (j : BlackPort p) :
    Measurable (fun h : Coordinates p.shape × Triangle => decorationWalkCost p h.1 i h.2 j) := by
  classical
  let hp : 0 < associatedCount p := by
    let : Nonempty (InteriorIndex p) := ⟨i⟩
    exact Nat.card_pos
  let k := portInterior p hp j
  by_cases hr : (interiorGraph p).Reachable i k
  · let w := selectedPatchWalk p hr
    have hStart := measurable_snd.dist ((measurable_referencePoint p i).comp
      (measurable_fst : Measurable (Prod.fst : Coordinates p.shape × Triangle → Coordinates p.shape)))
    have hCost := (measurable_patchWalkCost p w).comp
      (measurable_fst : Measurable (Prod.fst : Coordinates p.shape × Triangle → Coordinates p.shape))
    have hEnd := ((measurable_referencePoint p k).dist (measurable_portTrianglePoint p hp j)).comp
      (measurable_fst : Measurable (Prod.fst : Coordinates p.shape × Triangle → Coordinates p.shape))
    have hEq (q : Coordinates p.shape × Triangle) :
        decorationWalkCost p q.1 i q.2 j =
        dist q.2 (referencePoint p q.1 i) +
          (routeCost p ((i,referencePoint p q.1 i) :: patchWalkTail p q.1 w) +
            dist (referencePoint p q.1 k) (portTrianglePoint p q.1 hp j)) := by
      unfold decorationWalkCost
      dsimp only
      rw [dite_eq_left hr]
      change routeCost p ((i,q.2)::(((i,referencePoint p q.1 i)::patchWalkTail p q.1 w)++
        [(k,portTrianglePoint p q.1 hp j)])) = _
      rw [List.cons_append,routeCost,←List.cons_append,routeCost_concat,getLast_patchWalk]
      simp only [patchCharge,↓reduceIte,Subtype.dist_eq]
    simp_rw [hEq]
    exact hStart.add (hCost.add hEnd)
  · have he (q : Coordinates p.shape × Triangle) : decorationWalkCost p q.1 i q.2 j = 0 := by
      unfold decorationWalkCost
      dsimp only
      exact dite_eq_right hr
    simp_rw [he]
    exact measurable_const

/-- The literal length of the selected chart chain is Borel on the same
complete marked decoration, including its actual point in the triangle. -/
theorem measurable_decorationRouteLength : Measurable decorationRouteLength := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hCost : Measurable (fun h : (Coordinates p.shape × Triangle) × (InteriorIndex p × BlackPort p) =>
      decorationWalkCost p h.1.1 h.2.1 h.1.2 h.2.2) :=
    measurable_from_prod_countable_left fun q => measurable_decorationWalkCost p q.1 q.2
  let read (q : Coordinates p.shape × PatchRootMark p × BlackPort p) :=
    ((q.1,q.2.1.2.2),(q.2.1.1,q.2.2))
  have hRead : Measurable read := (measurable_fst.prodMk
    ((measurable_mark_point p).comp measurable_snd.fst)).prodMk
    (((measurable_mark_index p).comp measurable_snd.fst).prodMk measurable_snd.snd)
  exact hCost.comp hRead

/-- There is an actual chain contained in the original finite patch,
through the prescribed side midpoints, from the recorded area point to
the incoming cut. It gives a single length bound for all completions. -/
theorem actual_finite_decoration_chain_exact_length (p : PatchShape) (x : Coordinates p.shape)
    (m : PatchRootMark p) (hx : PatchCutRules p x) (j : BlackPort p) :
    let hp := mark_associatedCount_pos p m
    ∃ (n : ℕ) (q : Fin (n+1) → PatchPoint p),
      PatchChainAdmissible p x n q ∧ q 0 = (m.1,m.2.2) ∧
      q ⟨n,by omega⟩ = (portInterior p hp j,portTrianglePoint p x hp j) ∧
      (∀ f : Fin n, PatchMidpointStep p x (q f.castSucc) (q f.succ)) ∧
      patchLength p n q = decorationRouteLength ⟨p,(x,m,j)⟩ ∧
      patchLength p n q ≤ cutLength ⟨p,(x,m,j)⟩ := by
  classical
  intro hp
  let i := m.1
  let k := portInterior p hp j
  let a : PatchPoint p := (i,m.2.2)
  let b : PatchPoint p := (i,referencePoint p x i)
  let e : PatchPoint p := (k,portTrianglePoint p x hp j)
  have hReach := actual_interior_reachable p x hx i k
  let walk := selectedPatchWalk p hReach
  let tail := patchWalkTail p x walk
  let path := a :: ((b :: tail) ++ [e])
  let n := ((b :: tail) ++ [e]).length
  let q (f : Fin (n+1)) : PatchPoint p := path[f.val]'(by simpa only [path,List.length_cons] using f.isLt)
  have hLast := getLast_patchWalk p x walk
  have hChain : path.IsChain (PatchMidpointStep p x) :=
    isChain_decorationRoute p x walk m.2.2 (portTrianglePoint p x hp j)
  have hCost : routeCost p path ≤ cutLength ⟨p,(x,m,j)⟩ := by
    change routeCost p (a::b::(tail++[e])) ≤ _
    rw [routeCost,←List.cons_append,routeCost_concat,hLast]
    have hCard : (walk.length : ℝ) ≤ (associatedCount p : ℝ) := by
      rw [associatedCount,Nat.card_eq_fintype_card]
      exact Nat.cast_le.mpr (selectedPatchWalk_isPath p hReach).length_lt.le
    have hBound := (routeCost_walk_le p x walk).trans
      (mul_le_mul_of_nonneg_right hCard (mul_nonneg (by norm_num) (legSum_nonneg p x)))
    change routeCost p (b::tail) ≤ (associatedCount p : ℝ) * (2*legSum p x) at hBound
    unfold cutLength decorationLength
    simp only [a,b,e,i,k,patchCharge,↓reduceIte]
    linarith only [hBound]
  have hLinks (f : Fin n) : PatchMidpointStep p x (q f.castSucc) (q f.succ) :=
    (List.isChain_iff_getElem.mp hChain) f.val (by
      simpa only [path,List.length_cons,n,Nat.add_lt_add_iff_right] using f.isLt)
  have hExact : patchLength p n q = routeCost p path :=
    (routeCost_finSum p a ((b::tail)++[e])).symm
  refine ⟨n,q,fun f => midpointStep_glues p x _ _ (hLinks f),rfl,?_,hLinks,?_,hExact.trans_le hCost⟩
  · have hEndpoint : path.getLast (by simp [path]) = e :=
      List.getLast_concat (l := a::b::tail)
    have hg := List.getLast_eq_getElem (l := path) (by simp [path])
    exact hg.symm.trans hEndpoint
  · rw [hExact]
    change _ = decorationWalkCost p x i m.2.2 j
    unfold decorationWalkCost
    dsimp only
    rw [dite_eq_left hReach]

theorem actual_finite_decoration_chain (p : PatchShape) (x : Coordinates p.shape)
    (m : PatchRootMark p) (hx : PatchCutRules p x) (j : BlackPort p) :
    let hp := mark_associatedCount_pos p m
    ∃ (n : ℕ) (q : Fin (n+1) → PatchPoint p),
      PatchChainAdmissible p x n q ∧ q 0 = (m.1,m.2.2) ∧
      q ⟨n,by omega⟩ = (portInterior p hp j,portTrianglePoint p x hp j) ∧
      (∀ f : Fin n, PatchMidpointStep p x (q f.castSucc) (q f.succ)) ∧
      patchLength p n q ≤ cutLength ⟨p,(x,m,j)⟩ := by
  obtain ⟨n,q,hAdmissible,hStart,hEnd,hSteps,_,hCost⟩ :=
    actual_finite_decoration_chain_exact_length p x m hx j
  exact ⟨n,q,hAdmissible,hStart,hEnd,hSteps,hCost⟩


theorem actual_decorationRouteLength_bounds (p : PatchShape) (x : Coordinates p.shape)
    (m : PatchRootMark p) (hx : PatchCutRules p x) (j : BlackPort p) :
    0 ≤ decorationRouteLength ⟨p,(x,m,j)⟩ ∧
      decorationRouteLength ⟨p,(x,m,j)⟩ ≤ cutLength ⟨p,(x,m,j)⟩ := by
  obtain ⟨n,q,_,_,_,_,hExact,hCost⟩ := actual_finite_decoration_chain_exact_length p x m hx j
  rw [←hExact]
  refine ⟨?_,hCost⟩
  unfold patchLength
  apply Finset.sum_nonneg
  intro i _
  unfold patchCharge
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

private theorem patchWalkTail_length (p : PatchShape) (x : Coordinates p.shape) {i k : InteriorIndex p}
    (w : (interiorGraph p).Walk i k) :
    (patchWalkTail p x w).length = 3*w.length := by
  induction w with
  | nil => simp [patchWalkTail]
  | cons _ _ ih =>
    simp only [patchWalkTail,List.length_cons,ih,SimpleGraph.Walk.length_cons]
    omega

private theorem measurable_patchWalkTail_coordinate (p : PatchShape) {i k : InteriorIndex p}
    (w : (interiorGraph p).Walk i k) (fallback : PatchPoint p) (n : ℕ) :
    Measurable (fun x : Coordinates p.shape => ((patchWalkTail p x w)[n]?).getD fallback) := by
  induction w generalizing n with
  | nil => simpa only [patchWalkTail,List.getElem?_nil,Option.getD_none] using
      (measurable_const : Measurable (fun _ : Coordinates p.shape => fallback))
  | @cons i j k h w ih =>
    cases n with
    | zero =>
      simpa only [patchWalkTail,List.getElem?_cons_zero,Option.getD_some] using
        (measurable_const.prodMk (measurable_sideMidpoint p i (graphSide h).1) :
          Measurable fun x : Coordinates p.shape => (i,sideMidpoint p x i (graphSide h).1))
    | succ n =>
      cases n with
      | zero =>
        simpa only [patchWalkTail,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using
          (measurable_const.prodMk (measurable_sideMidpoint p j (graphSide h).2) :
            Measurable fun x : Coordinates p.shape => (j,sideMidpoint p x j (graphSide h).2))
      | succ n =>
        cases n with
        | zero =>
          simpa only [patchWalkTail,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using
            (measurable_const.prodMk (measurable_referencePoint p j) :
              Measurable fun x : Coordinates p.shape => (j,referencePoint p x j))
        | succ n =>
          simpa only [patchWalkTail,List.getElem?_cons_succ] using ih n

/-- For fixed marked triangle and port, choose every breakpoint in the
actual finite decoration route jointly Borel in the original geometric
coordinates. The route uses the same selected simple graph walk as
`decorationRouteLength`. -/
theorem actual_decoration_route_borel_coordinates (p : PatchShape) (i : InteriorIndex p)
    (a : Fin (interiorDegree p i)) (j : BlackPort p) (hp : 0 < associatedCount p)
    (hr : (interiorGraph p).Reachable i (portInterior p hp j)) :
    ∃ (n : ℕ) (Q : (Coordinates p.shape × Triangle) → Fin (n+1) → PatchPoint p),
      Measurable Q ∧ ∀ x z,
        Q (x,z) 0 = (i,z) ∧
        Q (x,z) (Fin.last n) = (portInterior p hp j,portTrianglePoint p x hp j) ∧
        PatchChainAdmissible p x n (Q (x,z)) ∧
        (∀ f : Fin n, PatchMidpointStep p x (Q (x,z) f.castSucc) (Q (x,z) f.succ)) ∧
        patchLength p n (Q (x,z)) = decorationRouteLength ⟨p,(x,⟨i,(a,z)⟩,j)⟩ := by
  classical
  let k := portInterior p hp j
  let w := selectedPatchWalk p hr
  let n := 3*w.length+2
  let route (x : Coordinates p.shape) (z : Triangle) : List (PatchPoint p) :=
    (i,z)::(((i,referencePoint p x i)::patchWalkTail p x w)++[(k,portTrianglePoint p x hp j)])
  have hLen (x : Coordinates p.shape) (z : Triangle) : (route x z).length = n+1 := by
    simp only [route,List.length_cons,List.length_append,List.length_nil,patchWalkTail_length,n]
  let Q (q : Coordinates p.shape × Triangle) (f : Fin (n+1)) : PatchPoint p :=
    (route q.1 q.2)[f.val]'(by rw [hLen]; exact f.isLt)
  refine ⟨n,Q,?_,?_⟩
  · apply Measurable.of_eval
    intro f
    let fallback : PatchPoint p := (i,triangleSide 0 0)
    have he : (fun z => Q z f) =
        fun q : Coordinates p.shape × Triangle => ((route q.1 q.2)[f.val]?).getD fallback := by
      funext q
      rw [List.getElem?_eq_getElem (by rw [hLen]; exact f.isLt),Option.getD_some]
    rw [he]
    obtain ⟨d,hd⟩ := f
    dsimp only
    cases d with
    | zero =>
      simpa only [route,List.getElem?_cons_zero,Option.getD_some] using
        (measurable_const.prodMk measurable_snd :
          Measurable fun q : Coordinates p.shape × Triangle => (i,q.2))
    | succ d =>
      cases d with
      | zero =>
        simpa only [route,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some] using
          (measurable_const.prodMk ((measurable_referencePoint p i).comp measurable_fst) :
            Measurable fun q : Coordinates p.shape × Triangle => (i,referencePoint p q.1 i))
      | succ d =>
        by_cases h : d < 3*w.length
        · have he (q : Coordinates p.shape × Triangle) : d < (patchWalkTail p q.1 w).length := by
            rw [patchWalkTail_length]
            exact h
          simp only [route,List.cons_append,List.getElem?_cons_succ,List.getElem?_append_left (he _)]
          exact (measurable_patchWalkTail_coordinate p w fallback d).comp measurable_fst
        · have hEq : d = 3*w.length := by dsimp only [n] at hd; omega
          have he (q : Coordinates p.shape × Triangle) : (patchWalkTail p q.1 w).length ≤ d := by
            rw [patchWalkTail_length,hEq]
          simp only [route,List.cons_append,List.getElem?_cons_succ,List.getElem?_append_right (he _),
            patchWalkTail_length,show d-3*w.length = 0 by omega,List.getElem?_cons_zero,Option.getD_some]
          exact measurable_const.prodMk ((measurable_portTrianglePoint p hp j).comp measurable_fst)
  · intro x z
    let b : PatchPoint p := (i,referencePoint p x i)
    let e : PatchPoint p := (k,portTrianglePoint p x hp j)
    let tail := patchWalkTail p x w
    have hChain : List.IsChain (PatchMidpointStep p x) (route x z) :=
      isChain_decorationRoute p x w z (portTrianglePoint p x hp j)
    have hSteps (f : Fin n) : PatchMidpointStep p x (Q (x,z) f.castSucc) (Q (x,z) f.succ) := by
      exact (List.isChain_iff_getElem.mp hChain) f.val (by
        simpa only [hLen] using Nat.succ_lt_succ f.isLt)
    refine ⟨rfl,?_,fun f => midpointStep_glues p x _ _ (hSteps f),hSteps,?_⟩
    · have hLast : (route x z).getLast (by simp [route]) = e :=
        List.getLast_concat (l := (i,z)::b::tail)
      have hi := List.getLast_eq_getElem (l := route x z) (by simp [route])
      have hN : (route x z).length-1 = n := by rw [hLen,Nat.add_sub_cancel]
      have he : (route x z)[n]'(by rw [hLen]; omega) = e := by
        simpa only [hN] using hi.symm.trans hLast
      exact he
    · have hN : ((b::tail)++[e]).length = n := by
        simp only [b,tail,e,List.length_cons,List.length_append,List.length_nil,patchWalkTail_length,n]
      have hSame : patchLength p n (Q (x,z)) = routeCost p (route x z) := by
        change patchLength p n (Q (x,z)) = routeCost p ((i,z)::((b::tail)++[e]))
        rw [routeCost_finSum]
        unfold patchLength
        apply Fintype.sum_equiv (finCongr hN.symm)
        intro f
        rfl
      rw [hSame,decorationRouteLength,decorationWalkCost]
      dsimp only
      rw [dite_eq_left hr]

end WP.V5.Brownian.BC.DecorationPath
