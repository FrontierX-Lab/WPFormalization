import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourFullWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeTurns
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses

/-! The folded and cubic turn indices belonging to each complete vertex
on the original physical opposite contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common CyclicReroot FirstCut SideDevelopment WP.V5.Brownian.BC.Geometry

private theorem actual_incoming_edge_within_two (t : FiniteTree) (e : Edge (.inl t)) :
    finiteContourEdgeWithinTwo t (addressVertex (.inl t) e.val e.property) e := by
  obtain ⟨p,h⟩ := e
  induction p using List.reverseRecOn with
  | nil => exact ⟨rootVertex _,addressVertex _ [] h,0,0,rfl,
      ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩,Or.inr (Or.inl rfl)⟩
  | append_singleton p b _ =>
    have hp := validAddress_of_snoc h
    exact ⟨addressVertex _ p hp,addressVertex _ (p++[b]) h,childSide b,0,rfl,
      ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩,Or.inr (Or.inl rfl)⟩

private theorem actual_child_edge_within_two (t : FiniteTree) {p : List Bool} {b : Bool}
    (hp : ValidAddress (.inl t) p) (he : ValidAddress (.inl t) (p++[b])) :
    finiteContourEdgeWithinTwo t (addressVertex (.inl t) p hp) ⟨p++[b],he⟩ :=
  ⟨addressVertex _ p hp,addressVertex _ (p++[b]) he,childSide b,0,rfl,
    ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩,Or.inl (Or.inl rfl)⟩

private theorem valid_actual_cubic_child {t : FiniteTree} {p : List Bool}
    {L R : AngleTree} {ab : ℝ × ℝ} (h : treeAfter (decode t.1 t.2) p = some (.node ab L R))
    (b : Bool) : ValidAddress (.inl t) (p++[b]) := by
  apply (finiteContourAddresses_iff t _).mp
  rw [mem_contourAddresses_iff]
  simp only [treeAfter,List.foldl_append,List.foldl_cons,List.foldl_nil] at h ⊢
  rw [h]
  cases b <;> rfl

/-- A fully included turn has two consecutive directed indices in
the original opposite list, with neither incident visit clipped. -/
def OriginalOppositeTurnInWindow (t : FiniteTree) (a b : ℕ) (q r : List Bool × Bool) : Prop :=
  ∃ i : ℕ, a ≤ i ∧ i+2 ≤ b ∧
    (finiteContourOppositeVisits t)[i]? = some q ∧
    (finiteContourOppositeVisits t)[i+1]? = some r

private theorem originalOppositeTurnInWindow_of_infix (t : FiniteTree) (s u : I)
    {q r : List Bool × Bool} {e f : Edge (.inl t)}
    (hQ : q.1 = e.val) (hR : r.1 = f.val)
    (hq : finiteContourOppositeEdgeFullyVisited t e s u)
    (hr : finiteContourOppositeEdgeFullyVisited t f s u)
    (hTurn : [q,r] <:+: finiteContourOppositeVisits t) :
    let D := (finiteContourOppositeVisits t).length
    OriginalOppositeTurnInWindow t ⌈(D:ℝ)*(s:ℝ)⌉₊ ⌊(D:ℝ)*(u:ℝ)⌋₊ q r := by
  intro D
  obtain ⟨pre,post,hL⟩ := hTurn
  have hLen : pre.length+2 ≤ D := by
    dsimp only [D]
    rw [←hL]
    simp
  let i : Fin D := ⟨pre.length,by omega⟩
  let j : Fin D := ⟨pre.length+1,by omega⟩
  have hi : (finiteContourOppositeVisits t)[i.val]? = some q := by
    rw [←hL,List.append_assoc,List.getElem?_append_right (show pre.length ≤ i.val from le_rfl)]
    simp [i]
  have hj : (finiteContourOppositeVisits t)[j.val]? = some r := by
    rw [←hL,List.append_assoc,List.getElem?_append_right (show pre.length ≤ j.val from Nat.le_succ _)]
    simp [j]
  have hi' : (finiteContourOppositeVisits t).get i = q :=
    Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hi)
  have hj' : (finiteContourOppositeVisits t).get j = r :=
    Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans hj)
  have hD : 0 < D := by omega
  have hA := (complete_contour_visit_iff D hD s u i.val).mp (hq i (hi' ▸ hQ))
  have hB := (complete_contour_visit_iff D hD s u j.val).mp (hr j (hj' ▸ hR))
  exact ⟨pre.length,hA.1,hB.2,hi,hj⟩

/-- Each completely visited marked vertex contributes the correct folded
turn or all three of its cubic turns in the same consecutive block. -/
theorem actual_complete_vertex_opposite_turns (t : FiniteTree) (s u : I)
    (v : Vertex (.inl t)) (p : List Bool) (hp : v.val = some p)
    (hFull : ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
      finiteContourOppositeEdgeFullyVisited t e s u) :
    let D := (finiteContourOppositeVisits t).length
    let turn := OriginalOppositeTurnInWindow t ⌈(D:ℝ)*(s:ℝ)⌉₊ ⌊(D:ℝ)*(u:ℝ)⌋₊
    match treeAfter (decode t.1 t.2) p with
    | none => False
    | some .nil => turn (p,true) (p,false)
    | some (.node _ _ _) =>
        turn (p,true) (p++[true],true) ∧
        turn (p++[true],false) (p++[false],true) ∧
        turn (p++[false],false) (p,false) := by
  intro D turn
  have hP : ValidAddress (.inl t) p := by
    have h := v.property
    rw [hp] at h
    exact h
  have hv : v = addressVertex (.inl t) p hP := Subtype.ext hp
  let e : Edge (.inl t) := ⟨p,hP⟩
  have he : finiteContourOppositeEdgeFullyVisited t e s u :=
    hFull e (hv.symm ▸ actual_incoming_edge_within_two t e)
  cases h : treeAfter (decode t.1 t.2) p with
  | none =>
    have hValid := (finiteContourAddresses_iff t p).mpr hP
    rw [mem_contourAddresses_iff,h] at hValid
    contradiction
  | some T =>
    cases T with
    | nil =>
      exact originalOppositeTurnInWindow_of_infix t s u rfl rfl he he
        (contourOppositeVisits_leaf_turn h)
    | node ab L R =>
      let r : Edge (.inl t) := ⟨p++[true],valid_actual_cubic_child h true⟩
      let l : Edge (.inl t) := ⟨p++[false],valid_actual_cubic_child h false⟩
      have hr : finiteContourOppositeEdgeFullyVisited t r s u :=
        hFull r (hv.symm ▸ actual_child_edge_within_two t hP r.property)
      have hl : finiteContourOppositeEdgeFullyVisited t l s u :=
        hFull l (hv.symm ▸ actual_child_edge_within_two t hP l.property)
      obtain ⟨h0,h1,h2⟩ := contourOppositeVisits_cubic_turns h
      exact ⟨originalOppositeTurnInWindow_of_infix t s u rfl rfl he hr h0,
        originalOppositeTurnInWindow_of_infix t s u rfl rfl hr hl h1,
        originalOppositeTurnInWindow_of_infix t s u rfl rfl hl he h2⟩

end WP.V5.Brownian.BC
