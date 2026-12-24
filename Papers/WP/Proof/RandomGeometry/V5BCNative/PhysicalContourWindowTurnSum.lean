import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCompleteTurns
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOppositeVisitReadout

/-! Sum original folded and cubic turn masses in a complete clock window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set
open scoped unitInterval BigOperators

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The actual vertex at the end of the indexed directed visit. The
implicit old-root marker also gives the totalized index its value. -/
def finiteOppositeTurnVertex (t : FiniteTree) (i : ℕ) : Vertex (.inl t) := by
  classical
  let tag := contourVisitEndTag (decode t.1 t.2) (finiteOppositeVisitAt t i)
  exact match tag with
  | none => rootVertex _
  | some (p,_) => if h : ValidAddress (.inl t) p then addressVertex _ p h else rootVertex _

private theorem finiteOppositeTurnVertex_eq (t : FiniteTree) (i : ℕ)
    (v : Vertex (.inl t)) (p : List Bool) (hv : v.val = some p) (q : List Bool × Bool)
    (hQ : (finiteContourOppositeVisits t)[i]? = some q)
    (hTag : (contourVisitEndTag (decode t.1 t.2) q).map Prod.fst = some p) :
    finiteOppositeTurnVertex t i = v := by
  have hp : ValidAddress (.inl t) p := by
    have h := v.property
    rw [hv] at h
    exact h
  obtain ⟨r,hR⟩ := Option.map_eq_some_iff.mp hTag
  rcases r with ⟨q',j⟩
  rcases hR with ⟨hTag',rfl⟩
  simp only [finiteOppositeTurnVertex,finiteOppositeVisitAt,hQ,Option.getD_some,hTag',hp,dite_true]
  exact Subtype.ext hv.symm

private theorem original_contour_end_entering (T : AngleTree) (p : List Bool) :
    (contourVisitEndTag T (p,true)).map Prod.fst = some p := by
  simp [contourVisitEndTag,contourCornerTag]

private theorem original_contour_end_child_return (T : AngleTree) (p : List Bool) (b : Bool) :
    (contourVisitEndTag T (p++[b],false)).map Prod.fst = some p := by
  have h : tagParent (p++[b]) = some p := by
    cases p with
    | nil => rfl
    | cons a p =>
      change some (((a::p)++[b]).dropLast) = some (a::p)
      rw [List.dropLast_concat]
  simp [contourVisitEndTag,contourCornerTag,h]

/-- In the original complete index window, charge each counted vertex
its actual one or three turns. All other turns have nonnegative mass. -/
theorem finiteOpposite_complete_window_counted_turn_mass (t : FiniteTree) (s u : I)
    (weight : ℕ → ℝ) (hPos : ∀ i, 0 ≤ weight i)
    (hFold : ∀ p i,
      treeAfter (decode t.1 t.2) p = some .nil →
      (finiteContourOppositeVisits t)[i]? = some (p,true) →
      (finiteContourOppositeVisits t)[i+1]? = some (p,false) →
      Real.pi ≤ weight i)
    (hCubic : ∀ p ab (L R : AngleTree) i j k,
      treeAfter (decode t.1 t.2) p = some (.node ab L R) →
      (finiteContourOppositeVisits t)[i]? = some (p,true) →
      (finiteContourOppositeVisits t)[i+1]? = some (p++[true],true) →
      (finiteContourOppositeVisits t)[j]? = some (p++[true],false) →
      (finiteContourOppositeVisits t)[j+1]? = some (p++[false],true) →
      (finiteContourOppositeVisits t)[k]? = some (p++[false],false) →
      (finiteContourOppositeVisits t)[k+1]? = some (p,false) →
      Real.pi ≤ weight i+weight j+weight k) :
    let D := (finiteContourOppositeVisits t).length
    let a := ⌈(D:ℝ)*(s:ℝ)⌉₊
    let b := ⌊(D:ℝ)*(u:ℝ)⌋₊
    let k := b-a-1
    let vertex (i : Fin k) := finiteOppositeTurnVertex t (a+i.val)
    ∃ G : Finset (Vertex (.inl t)),
      2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
        (G.card:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
      G ⊆ Finset.univ.image vertex ∧
      ∀ v ∈ G, Real.pi ≤ ∑ i ∈ Finset.univ.filter (fun i => vertex i = v), weight (a+i.val) := by
  classical
  intro D a b k vertex
  have hD : 0 < D := by
    dsimp only [D]
    rw [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
    have h := t.1.numLeaves_pos
    omega
  obtain ⟨G,hCount,hAddr,hVisit⟩ := finiteContourOpposite_radius_two_full_indices t s u
  have hSum (v : Vertex (.inl t)) (hv : v ∈ G) :
      Real.pi ≤ ∑ i ∈ Finset.univ.filter (fun i => vertex i = v), weight (a+i.val) := by
    obtain ⟨p,hP⟩ := hAddr v hv
    have hFull e he : finiteContourOppositeEdgeFullyVisited t e s u := fun i hi =>
      (complete_contour_visit_iff D hD s u i.val).mpr (hVisit v hv e he i hi)
    have hTurns := actual_complete_vertex_opposite_turns t s u v p hP hFull
    let T := decode t.1 t.2
    change (match treeAfter T p with
      | none => False
      | some .nil => OriginalOppositeTurnInWindow t a b (p,true) (p,false)
      | some (.node _ _ _) =>
          OriginalOppositeTurnInWindow t a b (p,true) (p++[true],true) ∧
          OriginalOppositeTurnInWindow t a b (p++[true],false) (p++[false],true) ∧
          OriginalOppositeTurnInWindow t a b (p++[false],false) (p,false)) at hTurns
    let A : Finset (Fin k) := Finset.univ.filter (fun i => vertex i = v)
    have hIndex (i : ℕ) (hi : a ≤ i) (hi' : i+2 ≤ b) : i-a < k := by dsimp only [k]; omega
    have hRead (i : ℕ) (hi : a ≤ i) (hi' : i+2 ≤ b) :
        a + (⟨i-a,hIndex i hi hi'⟩ : Fin k).val = i := by simp [Nat.add_sub_of_le hi]
    have hMem (i : ℕ) (hi : a ≤ i) (hi' : i+2 ≤ b) (q : List Bool × Bool)
        (hq : (finiteContourOppositeVisits t)[i]? = some q)
        (hTag : (contourVisitEndTag T q).map Prod.fst = some p) :
        (⟨i-a,hIndex i hi hi'⟩ : Fin k) ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      dsimp only [vertex]
      rw [hRead i hi hi']
      exact finiteOppositeTurnVertex_eq t i v p hP q hq hTag
    cases h : treeAfter T p with
    | none => rw [h] at hTurns; exact hTurns.elim
    | some S =>
      cases S with
      | nil =>
        rw [h] at hTurns
        obtain ⟨i,hi,hi',hI,hI'⟩ := hTurns
        let i' : Fin k := ⟨i-a,hIndex i hi hi'⟩
        have hiA : i' ∈ A := hMem i hi hi' _ hI (original_contour_end_entering T p)
        have hBound : weight (a+i'.val) ≤ ∑ j ∈ A, weight (a+j.val) :=
          Finset.single_le_sum (fun j _ => hPos (a+j.val)) hiA
        rw [hRead i hi hi'] at hBound
        exact (hFold p i h hI hI').trans hBound
      | node ab L R =>
        rw [h] at hTurns
        obtain ⟨⟨i,hi,hi',hI,hI'⟩,⟨j,hj,hj',hJ,hJ'⟩,⟨l,hl,hl',hL,hL'⟩⟩ := hTurns
        let i' : Fin k := ⟨i-a,hIndex i hi hi'⟩
        let j' : Fin k := ⟨j-a,hIndex j hj hj'⟩
        let l' : Fin k := ⟨l-a,hIndex l hl hl'⟩
        have hiA : i' ∈ A := hMem i hi hi' _ hI (original_contour_end_entering T p)
        have hjA : j' ∈ A := hMem j hj hj' _ hJ (original_contour_end_child_return T p true)
        have hlA : l' ∈ A := hMem l hl hl' _ hL (original_contour_end_child_return T p false)
        have hij : i' ≠ j' := by
          intro he
          have hEq := congrArg (fun r : Fin k => a+r.val) he
          rw [hRead i hi hi',hRead j hj hj'] at hEq
          rw [hEq,hJ] at hI
          exact Bool.false_ne_true (congrArg Prod.snd (Option.some.inj hI))
        have hil : i' ≠ l' := by
          intro he
          have hEq := congrArg (fun r : Fin k => a+r.val) he
          rw [hRead i hi hi',hRead l hl hl'] at hEq
          rw [hEq,hL] at hI
          exact Bool.false_ne_true (congrArg Prod.snd (Option.some.inj hI))
        have hjl : j' ≠ l' := by
          intro he
          have hEq := congrArg (fun r : Fin k => a+r.val) he
          rw [hRead j hj hj',hRead l hl hl'] at hEq
          rw [hEq,hL] at hJ
          have bad := congrArg (fun r : List Bool × Bool => r.1) (Option.some.inj hJ)
          simpa only [Prod.fst,List.append_cancel_left_eq,List.cons.injEq,Bool.false_eq_true,false_and] using bad
        have hSub : ({i',j',l'} : Finset (Fin k)) ⊆ A := by
          intro e he
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          exacts [hiA,hjA,hlA]
        have hBound := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => hPos (a+z.val))
        have hNot : i' ∉ ({j',l'} : Finset (Fin k)) := by simp [hij,hil]
        rw [Finset.sum_insert hNot,Finset.sum_insert (Finset.notMem_singleton.mpr hjl),
          Finset.sum_singleton,hRead i hi hi',hRead j hj hj',hRead l hl hl'] at hBound
        exact (hCubic p ab L R i j l h hI hI' hJ hJ' hL hL').trans
          ((add_assoc _ _ _).le.trans hBound)
  refine ⟨G,hCount,?_,hSum⟩
  intro v hv
  by_contra hn
  have h0 : Finset.univ.filter (fun i => vertex i = v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
  have h := hSum v hv
  rw [h0,Finset.sum_empty] at h
  exact (not_le_of_gt Real.pi_pos) h

end WP.V5.Brownian.BC
