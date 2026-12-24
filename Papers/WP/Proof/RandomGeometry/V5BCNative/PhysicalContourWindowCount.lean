import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSubtreeWindows
import Mathlib.Order.Interval.Finset.Nat

/-! A discrete traversal window loses only a boundary error controlled by
the active ancestor stacks at its two ends. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The actual finite addresses appearing as visits in the contour. -/
def contourAddresses (T : AngleTree) : Finset (List Bool) :=
  (contourEdgeVisits T).toFinset.image Prod.fst

/-- The height including the incoming edge at the root of the tree. -/
def contourStackHeight (T : AngleTree) : ℕ :=
  (contourAddresses T).sup (fun p => p.length + 1)

/-- An edge is fully visited in the half-open interval of step indices
when both its entering and returning visits are in that interval. -/
def contourCompleteAddresses (T : AngleTree) (a b : ℕ) : Finset (List Bool) :=
  (contourAddresses T).filter fun p =>
    a ≤ (contourEdgeVisits T).idxOf (p,true) ∧ (contourEdgeVisits T).idxOf (p,false) < b

/-- Addresses on the stack just before the indexed step. -/
def contourActiveAddresses (T : AngleTree) (k : ℕ) : Finset (List Bool) :=
  (contourAddresses T).filter fun p =>
    (contourEdgeVisits T).idxOf (p,true) < k ∧ k ≤ (contourEdgeVisits T).idxOf (p,false)

private theorem mem_contourEdgeVisits_iff (T : AngleTree) (p : List Bool) (b : Bool) :
    (p,b) ∈ contourEdgeVisits T ↔ (treeAfter T p).isSome = true := by
  have he : (p,b) ∈ contourEdgeVisits T ↔
      (p,b) ∈ (contourEdgeVisits T).filter (fun q => decide (q.1 = p)) := by
    simp only [List.mem_filter,decide_true,and_true]
  rw [he,contourEdgeVisits_filter_address]
  by_cases hp : (treeAfter T p).isSome = true <;> cases b <;> simp [hp]

/-- Visited addresses are exactly the valid addresses of the decoded tree. -/
theorem mem_contourAddresses_iff (T : AngleTree) (p : List Bool) :
    p ∈ contourAddresses T ↔ (treeAfter T p).isSome = true := by
  constructor
  · intro h
    obtain ⟨⟨q,b⟩,hq,rfl⟩ := Finset.mem_image.mp h
    exact (mem_contourEdgeVisits_iff T q b).mp (List.mem_toFinset.mp hq)
  · intro h
    exact Finset.mem_image.mpr ⟨(p,true),List.mem_toFinset.mpr
      ((mem_contourEdgeVisits_iff T p true).mpr h),rfl⟩

/-- Both directed visits of a valid address have legitimate contour indices. -/
theorem contourIdxOf_lt {T : AngleTree} {p : List Bool} (h : p ∈ contourAddresses T)
    (b : Bool) : (contourEdgeVisits T).idxOf (p,b) < (contourEdgeVisits T).length :=
  List.idxOf_lt_length_of_mem ((mem_contourEdgeVisits_iff T p b).mpr ((mem_contourAddresses_iff T p).mp h))

/-- The entry index of a valid address precedes its return index. -/
theorem contourEntering_le_returning (T : AngleTree) {p : List Bool}
    (hp : p ∈ contourAddresses T) :
    (contourEdgeVisits T).idxOf (p,true) ≤ (contourEdgeVisits T).idxOf (p,false) := by
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p).mp hp)
  have h : (contourEdgeVisits T)[(contourEdgeVisits T).idxOf (p,true)]? = some (p,true) := by
    rw [List.getElem?_eq_getElem (contourIdxOf_lt hp true),List.getElem_idxOf]
  exact ((contourEdgeVisits_subtree_indices hU h).mpr ⟨[],by simp⟩).2

/-- The active stack on either end of any discrete contour window has
at most one edge per depth in the original tree. -/
theorem contourActiveAddresses_card_le (T : AngleTree) (k : ℕ) :
    (contourActiveAddresses T k).card ≤ contourStackHeight T := by
  by_cases hk : k < (contourEdgeVisits T).length
  · let q := (contourEdgeVisits T)[k]
    have hq : (contourEdgeVisits T)[k]? = some q := List.getElem?_eq_getElem hk
    have hqMem : q.1 ∈ contourAddresses T := Finset.mem_image.mpr
      ⟨q,List.mem_toFinset.mpr (List.getElem_mem hk),rfl⟩
    have hqLen : q.1.length+1 ≤ contourStackHeight T :=
      Finset.le_sup (f:=fun p => p.length+1) hqMem
    have hPref (p : List Bool) (hp : p ∈ contourActiveAddresses T k) : p <+: q.1 := by
      obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p).mp hp)
      exact (contourEdgeVisits_subtree_indices hU hq).mp ⟨hi.1.le,hi.2⟩
    rw [← Finset.card_range (contourStackHeight T)]
    apply Finset.card_le_card_of_injOn List.length
    · intro p hp
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (hPref p hp).length_le) hqLen)
    · intro p hp r hr he
      calc
        p = q.1.take p.length := List.prefix_iff_eq_take.mp (hPref p hp)
        _ = q.1.take r.length := congrArg q.1.take he
        _ = r := (List.prefix_iff_eq_take.mp (hPref r hr)).symm
  · have hEmpty : contourActiveAddresses T k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,_,hk'⟩ := Finset.mem_filter.mp hp
      exact hk (hk'.trans_lt (contourIdxOf_lt hp false))
    simp [hEmpty]

/-- All steps in a window are accounted for by completely visited
addresses and the ancestor stacks at the two endpoints. -/
theorem contourCompleteAddresses_card_lower (T : AngleTree) {a b : ℕ}
    (hb : b ≤ (contourEdgeVisits T).length) :
    b-a ≤ 2 * (contourCompleteAddresses T a b).card + 4*contourStackHeight T := by
  let l := contourEdgeVisits T
  let W := Finset.Ico a b
  let visit (j : W) : List Bool × Bool :=
    l[j.val]'((Finset.mem_Ico.mp j.property).2.trans_le hb)
  let K := (contourCompleteAddresses T a b ∪ contourActiveAddresses T a) ∪ contourActiveAddresses T b
  have hInj : Function.Injective visit := by
    intro i j he
    apply Subtype.ext
    exact (contourEdgeVisits_nodup T).getElem_inj_iff.mp he
  have hInside : MapsTo visit (↑W.attach : Set W) (↑(K ×ˢ (Finset.univ : Finset Bool)) : Set (List Bool × Bool)) := by
    intro i _
    let q := visit i
    let p := q.1
    have hi := Finset.mem_Ico.mp i.property
    have hp : p ∈ contourAddresses T := Finset.mem_image.mpr
      ⟨q,List.mem_toFinset.mpr (List.getElem_mem (hi.2.trans_le hb)),rfl⟩
    have hEq : l.idxOf q = i.val :=
      (contourEdgeVisits_nodup T).idxOf_getElem i.val (hi.2.trans_le hb)
    have hOrder := contourEntering_le_returning T hp
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    change p ∈ K
    by_cases hA : a ≤ l.idxOf (p,true)
    · by_cases hB : l.idxOf (p,false) < b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp,hA,hB⟩))
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨hp,?_,le_of_not_gt hB⟩
        cases he : q.2
        · have hz : q = (p,false) := Prod.ext rfl he
          rw [hz] at hEq
          exact hOrder.trans_lt (hEq.symm ▸ hi.2)
        · have hz : q = (p,true) := Prod.ext rfl he
          rw [hz] at hEq
          exact hEq.symm ▸ hi.2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hp,lt_of_not_ge hA,?_⟩
      cases he : q.2
      · have hz : q = (p,false) := Prod.ext rfl he
        rw [hz] at hEq
        exact hEq.symm ▸ hi.1
      · have hz : q = (p,true) := Prod.ext rfl he
        rw [hz] at hEq
        exact (hEq.symm ▸ hi.1).trans hOrder
  have hCard := Finset.card_le_card_of_injOn visit hInside hInj.injOn
  have hK : K.card ≤ (contourCompleteAddresses T a b).card +
      (contourActiveAddresses T a).card + (contourActiveAddresses T b).card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le (contourCompleteAddresses T a b)
        (contourActiveAddresses T a)) _)
  have hA := contourActiveAddresses_card_le T a
  have hB := contourActiveAddresses_card_le T b
  rw [Finset.card_attach,Nat.card_Ico,Finset.card_product,Finset.card_univ,Fintype.card_bool] at hCard
  omega

/-- Above a vertex, this ancestor is two steps lower in address length,
or the root address if the vertex is closer to the root. -/
def contourTwoStepAncestor (p : List Bool) : List Bool :=
  p.take (p.length - 2)

/-- Complete visits with their original two-step ancestor block
entirely in the same discrete window. -/
def contourTwoStepCompleteAddresses (T : AngleTree) (a b : ℕ) : Finset (List Bool) :=
  (contourCompleteAddresses T a b).filter fun p =>
    contourTwoStepAncestor p ∈ contourCompleteAddresses T a b

/-- Every prefix of a visited address is itself an actual visited address. -/
theorem contourAddresses_prefix {T : AngleTree} {p q : List Bool}
    (hp : p <+: q) (hq : q ∈ contourAddresses T) : p ∈ contourAddresses T := by
  obtain ⟨r,hr⟩ := hp
  subst q
  have hq := (mem_contourAddresses_iff T (p ++ r)).mp hq
  unfold treeAfter at hq
  rw [List.foldl_append] at hq
  apply (mem_contourAddresses_iff T p).mpr
  cases he : treeAfter T p with
  | some U => rfl
  | none =>
    change (r.foldl (fun z b => z.bind (treeChild b)) (treeAfter T p)).isSome = true at hq
    rw [he,List.foldl_fixed' (fun b => (rfl : (none:Option AngleTree).bind (treeChild b) = none))] at hq
    contradiction

private theorem contour_complete_badAncestor {T : AngleTree} {a b : ℕ}
    {p : List Bool} (hp : p ∈ contourCompleteAddresses T a b)
    (hAnc : contourTwoStepAncestor p ∉ contourCompleteAddresses T a b) :
    contourTwoStepAncestor p ∈ contourActiveAddresses T a ∪ contourActiveAddresses T b := by
  let p₀ := contourTwoStepAncestor p
  let l := contourEdgeVisits T
  have hp₀ : p₀ <+: p := ⟨p.drop (p.length-2),List.take_append_drop _ _⟩
  obtain ⟨hValid,ha,hb⟩ := Finset.mem_filter.mp hp
  have hValid₀ := contourAddresses_prefix hp₀ hValid
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p₀).mp hValid₀)
  have hAt (k : Bool) : l[l.idxOf (p,k)]? = some (p,k) := by
    rw [List.getElem?_eq_getElem (contourIdxOf_lt hValid k),List.getElem_idxOf]
  have hEnter := ((contourEdgeVisits_subtree_indices hU (hAt true)).mpr hp₀).1
  have hReturn := ((contourEdgeVisits_subtree_indices hU (hAt false)).mpr hp₀).2
  have hOrder := contourEntering_le_returning T hValid
  by_cases hLow : a ≤ l.idxOf (p₀,true)
  · have hEnd : b ≤ l.idxOf (p₀,false) := le_of_not_gt fun h =>
      hAnc (Finset.mem_filter.mpr ⟨hValid₀,hLow,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hValid₀,hEnter.trans_lt (hOrder.trans_lt hb),hEnd⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hValid₀,lt_of_not_ge hLow,ha.trans (hOrder.trans hReturn)⟩)

private def twoStepSuffixes : Finset (List Bool) :=
  {[],[false],[true],[false,false],[false,true],[true,false],[true,true]}

private theorem mem_twoStepSuffixes {p : List Bool} (hp : p.length ≤ 2) :
    p ∈ twoStepSuffixes := by
  rcases p with _ | ⟨a,p⟩
  · decide
  rcases p with _ | ⟨b,p⟩
  · cases a <;> decide
  rcases p with _ | ⟨c,p⟩
  · cases a <;> cases b <;> decide
  simp only [List.length_cons] at hp
  omega

/-- Every visit below a complete two-step ancestor is in the same
discrete window, including all descendant side visits. -/
theorem contourTwoStepComplete_visit_in_window {T : AngleTree} {a b : ℕ} {p : List Bool}
    (hp : p ∈ contourTwoStepCompleteAddresses T a b) {i : ℕ} {q : List Bool × Bool}
    (hVisit : (contourEdgeVisits T)[i]? = some q) (hPref : contourTwoStepAncestor p <+: q.1) :
    a ≤ i ∧ i < b := by
  obtain ⟨hAnc,ha,hb⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).2
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T _).mp hAnc)
  obtain ⟨hLeft,hRight⟩ := (contourEdgeVisits_subtree_indices hU hVisit).mpr hPref
  exact ⟨ha.trans hLeft,hRight.trans_lt hb⟩

/-- The number of complete two-step ancestor blocks loses only
a bounded multiple of the stack height at the two cuts. -/
theorem contourTwoStepCompleteAddresses_card_lower (T : AngleTree) {a b : ℕ}
    (hb : b ≤ (contourEdgeVisits T).length) :
    b-a ≤ 2*(contourTwoStepCompleteAddresses T a b).card + 32*contourStackHeight T := by
  let C := contourCompleteAddresses T a b
  let G := contourTwoStepCompleteAddresses T a b
  let Bad := C.filter (fun p => contourTwoStepAncestor p ∉ C)
  let A := contourActiveAddresses T a ∪ contourActiveAddresses T b
  let f (p : List Bool) := (contourTwoStepAncestor p,p.drop (p.length-2))
  have hf : MapsTo f (↑Bad : Set (List Bool)) (↑(A ×ˢ twoStepSuffixes) : Set (List Bool × List Bool)) := by
    intro p hp
    obtain ⟨hC,hBad⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨contour_complete_badAncestor hC hBad,
      mem_twoStepSuffixes (by rw [List.length_drop]; omega)⟩
  have hi : Function.Injective f := by
    intro p q h
    have h' := congrArg (fun r : List Bool × List Bool => r.1 ++ r.2) h
    simpa only [f,contourTwoStepAncestor,List.take_append_drop] using h'
  have hBad := Finset.card_le_card_of_injOn f hf hi.injOn
  rw [Finset.card_product,show twoStepSuffixes.card = 7 by decide] at hBad
  have hA : A.card ≤ (contourActiveAddresses T a).card + (contourActiveAddresses T b).card :=
    Finset.card_union_le _ _
  have hDis : Disjoint G Bad := Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
    (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₁).2
  have hUnion : G ∪ Bad = C := by
    ext p
    simp only [G,contourTwoStepCompleteAddresses,Bad,C,Finset.mem_union,Finset.mem_filter]
    tauto
  have hSplit : G.card + Bad.card = C.card := by
    rw [←Finset.card_union_of_disjoint hDis,hUnion]
  have hLeft := contourActiveAddresses_card_le T a
  have hRight := contourActiveAddresses_card_le T b
  have hBound := contourCompleteAddresses_card_lower T (a := a) hb
  change b-a ≤ 2*G.card + 32*contourStackHeight T
  change b-a ≤ 2*C.card + 4*contourStackHeight T at hBound
  omega

end WP.V5.Brownian.BC
