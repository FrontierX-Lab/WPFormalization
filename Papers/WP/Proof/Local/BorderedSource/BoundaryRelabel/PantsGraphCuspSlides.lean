import Papers.WP.Proof.External.MulticurveCutData

/-! A boundary label can be brought next to another along a simple
path of the trivalent dual graph by elementary side exchanges. The path
uses the original half-edge labels, including loops and parallel edges. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

abbrev HalfEdge (r : ℕ) := Fin r × Fin 2
abbrev Slot (n r : ℕ) := Fin n ⊕ HalfEdge r
abbrev Incidence (n r : ℕ) (V : Type*) := Slot n r → V

private def opposite {r : ℕ} (e : HalfEdge r) : HalfEdge r := (e.1,e.2.rev)

private def trivalent {n r : ℕ} {V : Type*} (a : Incidence n r V) : Prop :=
  ∀ v : V, Nat.card {s : Slot n r // a s = v} = 3

private def swapSides {n r : ℕ} {V : Type*} (a : Incidence n r V)
    (p q : Slot n r) : Incidence n r V := a ∘ Equiv.swap p q

private theorem swapSides_trivalent {n r : ℕ} {V : Type*} (a : Incidence n r V)
    (h : trivalent a) (p q : Slot n r) : trivalent (swapSides a p q) := by
  classical
  intro v
  let e := Equiv.swap p q
  let e' : {s : Slot n r // swapSides a p q s = v} ≃ {s : Slot n r // a s = v} :=
    { toFun := fun s => ⟨e s.val,s.property⟩
      invFun := fun s => ⟨e.symm s.val,by
        change a (e (e.symm s.val)) = v
        rw [e.apply_symm_apply,s.property]⟩
      left_inv := fun s => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun s => Subtype.ext (e.apply_symm_apply _) }
  exact (Nat.card_congr e').trans (h v)

private theorem exists_third_slot {n r : ℕ} {V : Type*} (a : Incidence n r V) (h : trivalent a)
    (v : V) (p q : Slot n r) : ∃ s : Slot n r, a s = v ∧ s ≠ p ∧ s ≠ q := by
  classical
  by_contra hNone
  push Not at hNone
  let P := {s : Slot n r // a s = v}
  have hEvery : ∀ s : P, s.val ∈ ({p,q} : Finset (Slot n r)) := by
    intro s
    have h' := hNone s.val s.property
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra hh
    exact hh (Or.inr (h' (fun hp => hh (Or.inl hp))))
  let f : P → ({p,q} : Finset (Slot n r)) := fun s => ⟨s.val,hEvery s⟩
  have hf : Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun q : ({p,q} : Finset (Slot n r)) => q.val) he)
  have hCard := Nat.card_le_card_of_injective f hf
  have h₂ : ({p,q} : Finset (Slot n r)).card ≤ 2 := by
    calc
      _ ≤ ({q} : Finset (Slot n r)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  rw [h v, Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  omega

/-- The combinatorial incidence change of an elementary A-move with
one external slot being a cusp. The common internal edge keeps both its
half-side incidences. -/
def cuspSlide {n r : ℕ} {V : Type*} (a b : Incidence n r V) : Prop :=
  ∃ (i : Fin n) (e : HalfEdge r) (s : Slot n r),
    a (.inl i) = a (.inr e) ∧ a (.inl i) ≠ a (.inr (opposite e)) ∧
    a s = a (.inr (opposite e)) ∧ s ≠ .inr (opposite e) ∧
    b = swapSides a (.inl i) s

/-- Moving one cusp across an adjacent pair of pants preserves the
three individual side slots of every pants vertex. -/
theorem cuspSlide_preserves_trivalence {n r : ℕ} {V : Type*} {a b : Incidence n r V}
    (h : ∀ v : V, Nat.card {s : Slot n r // a s = v} = 3) (hMove : cuspSlide a b) :
    ∀ v : V, Nat.card {s : Slot n r // b s = v} = 3 := by
  obtain ⟨i,_,s,_,_,_,_,rfl⟩ := hMove
  exact swapSides_trivalent a h (.inl i) s

private def halfEdgePath {n r : ℕ} {V : Type*} (a : Incidence n r V)
    (vs : List V) (es : List (HalfEdge r)) : Prop :=
  match vs,es with
  | [_],[] => True
  | v::w::tail,e::edges =>
    a (.inr e) = v ∧ a (.inr (opposite e)) = w ∧ halfEdgePath a (w::tail) edges
  | _,_ => False

private theorem halfEdgePath_incidence
    {n r : ℕ} {V : Type*} {a : Incidence n r V} {vs : List V} {es : List (HalfEdge r)}
    (h : halfEdgePath a vs es) (e : HalfEdge r) (he : e ∈ es) :
    a (.inr e) ∈ vs ∧ a (.inr (opposite e)) ∈ vs := by
  classical
  induction es generalizing vs with
  | nil => simp at he
  | cons p es ih =>
    cases vs with
    | nil => simp [halfEdgePath] at h
    | cons v vs =>
      cases vs with
      | nil => simp [halfEdgePath] at h
      | cons w tail =>
        obtain ⟨h₁,h₂,hPath⟩ := h
        rcases List.mem_cons.mp he with he | he
        · subst e
          rw [h₁,h₂]
          simp
        · obtain ⟨ha,hb⟩ := ih hPath he
          exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb⟩

private theorem halfEdgePath_transfer
    {n r : ℕ} {V : Type*} {a b : Incidence n r V} {vs : List V} {es : List (HalfEdge r)}
    (h : halfEdgePath a vs es)
    (he : ∀ e ∈ es, b (.inr e) = a (.inr e) ∧ b (.inr (opposite e)) = a (.inr (opposite e))) :
    halfEdgePath b vs es := by
  induction es generalizing vs with
  | nil => cases vs with
    | nil => exact h
    | cons v vs => cases vs <;> exact h
  | cons p es ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      cases vs with
      | nil => exact h
      | cons w tail =>
        obtain ⟨h₁,h₂,h₀⟩ := h
        obtain ⟨he₁,he₂⟩ := he p (by simp)
        exact ⟨he₁.trans h₁,he₂.trans h₂,ih h₀ (fun e he' => he e (List.mem_cons_of_mem _ he'))⟩

private theorem swapSides_apply_self {n r : ℕ} {V : Type*} (a : Incidence n r V) (p q : Slot n r) :
    swapSides a p q p = a q := by
  classical
  simp [swapSides]

private theorem swapSides_apply_other {n r : ℕ} {V : Type*} (a : Incidence n r V)
    (p q s : Slot n r) (hp : s ≠ p) (hq : s ≠ q) : swapSides a p q s = a s := by
  classical
  simp [swapSides,Equiv.swap_apply_of_ne_of_ne hp hq]

/-- Along a simple path beginning at the first cusp's vertex and ending
at the other cusp's vertex, finitely many swaps at the intervening
adjacent pants put both labels on one vertex. The opposite half-edge is
never swapped, even when there are parallel edges or loops elsewhere. -/
theorem finite_cusp_slides_along_pants_path
    {n r : ℕ} {V : Type*} (a : Incidence n r V) (ha : trivalent a)
    (i j : Fin n) (hij : i ≠ j)
    (v : V) (vs : List V) (es : List (HalfEdge r))
    (hv : a (.inl i) = v) (hj : a (.inl j) = (v::vs).getLast (by simp))
    (hSimple : (v::vs).Nodup) (hPath : halfEdgePath a (v::vs) es) :
    ∃ b : Incidence n r V, Relation.ReflTransGen cuspSlide a b ∧ b (.inl i) = b (.inl j) := by
  classical
  induction es generalizing a v vs with
  | nil =>
    cases vs with
    | nil => exact ⟨a,.refl,hv.trans hj.symm⟩
    | cons w tail => simp [halfEdgePath] at hPath
  | cons e es ih =>
    cases vs with
    | nil => simp [halfEdgePath] at hPath
    | cons w tail =>
      obtain ⟨hLeft,hRight,hRest⟩ := hPath
      have hNodup := List.nodup_cons.mp hSimple
      have hvw : v ≠ w := fun he => hNodup.1 (he.symm ▸ List.mem_cons_self ..)
      let p : Slot n r := .inl i
      let q : Slot n r := .inl j
      let rt : Slot n r := .inr (opposite e)
      let guard : Slot n r := match es with | [] => q | f::_ => .inr f
      obtain ⟨s,hs,hsRt,hsGuard⟩ := exists_third_slot a ha w rt guard
      let b := swapSides a p s
      have hT : cuspSlide a b := ⟨i,e,s,hv.trans hLeft.symm,by rwa [hv,hRight],
        hs.trans hRight.symm,hsRt,rfl⟩
      have hiB : b (.inl i) = w := (swapSides_apply_self a p s).trans hs
      have hsQ : s ≠ q := by
        intro he
        cases es with
        | nil => exact hsGuard he
        | cons f rest =>
          have hjw : a q = w := he ▸ hs
          have hTail : tail ≠ [] := by
            intro hn
            subst tail
            simp [halfEdgePath] at hRest
          have hLast (hh : (w::tail).getLast (by simp) = w) : False := by
            have hMem : (w::tail).getLast (by simp) ∈ tail := by
              rw [List.getLast_cons hTail]
              exact List.getLast_mem hTail
            exact (List.nodup_cons.mp hNodup.2).1 (hh ▸ hMem)
          exact hLast (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hj.symm.trans hjw)
      have hqP : q ≠ p := fun he => hij (Sum.inl_injective he).symm
      have hjB : b (.inl j) = (w::tail).getLast (by simp) :=
        (swapSides_apply_other a p s q hqP hsQ.symm).trans
          (hj.trans (List.getLast_cons (show w :: tail ≠ [] by simp)))
      have hRemaining (f : HalfEdge r) (hf : f ∈ es) :
          b (.inr f) = a (.inr f) ∧ b (.inr (opposite f)) = a (.inr (opposite f)) := by
        have hSlots (k : HalfEdge r) (hK : k = f ∨ k = opposite f) : (.inr k : Slot n r) ≠ s := by
          intro hk
          have hw : a (.inr k) = w := hk ▸ hs
          cases es with
          | nil => simp at hf
          | cons f₀ rest =>
            cases tail with
            | nil => simp [halfEdgePath] at hRest
            | cons u tail =>
              obtain ⟨_hf₀,hOpp,hSub⟩ := hRest
              rcases List.mem_cons.mp hf with he | he
              · subst f
                rcases hK with rfl | rfl
                · exact hsGuard hk.symm
                · exact (List.nodup_cons.mp hNodup.2).1 ((hOpp.symm.trans hw).symm ▸ List.mem_cons_self ..)
              · have hEnd := halfEdgePath_incidence hSub f he
                have hkw : a (.inr k) ∈ u::tail := by
                  rcases hK with rfl | rfl
                  · exact hEnd.1
                  · exact hEnd.2
                exact (List.nodup_cons.mp hNodup.2).1 (hw ▸ hkw)
        exact ⟨swapSides_apply_other a p s _ (by simp [p]) (hSlots f (Or.inl rfl)),
          swapSides_apply_other a p s _ (by simp [p]) (hSlots (opposite f) (Or.inr rfl))⟩
      have hPathB : halfEdgePath b (w::tail) es := halfEdgePath_transfer hRest hRemaining
      obtain ⟨c,hStep,hEqual⟩ := ih b (swapSides_trivalent a ha p s) w tail hiB hjB hNodup.2 hPathB
      exact ⟨c,(Relation.ReflTransGen.single hT).trans hStep,hEqual⟩

open WP.External

/-- The original cut dictionary, with every true cusp and both physical
halves of each cut edge as side indices. -/
def multicurveIncidence {n r : ℕ} (D : MulticurveCutData n r) :
    Incidence n r (Fin D.components) := Sum.elim D.cuspVertex D.edgeVertex

private theorem multicurveIncidence_trivalent {n r : ℕ} (D : MulticurveCutData n r)
    (hD : ∀ v : Fin D.components, D.boundaryCount v = 3) :
    trivalent (multicurveIncidence D) := by
  intro v
  let E : {s : Slot n r // multicurveIncidence D s = v} ≃ D.Boundary v :=
    { toFun := fun s => match s with
        | ⟨.inl j,hj⟩ => .inl ⟨j,hj⟩
        | ⟨.inr e,he⟩ => .inr ⟨e,he⟩
      invFun := fun s => match s with
        | .inl j => ⟨.inl j.val,j.property⟩
        | .inr e => ⟨.inr e.val,e.property⟩
      left_inv := by rintro ⟨j | e,h⟩ <;> rfl
      right_inv := by rintro (j | e) <;> rfl }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card]
  exact hD v

private theorem opposite_opposite {r : ℕ} (e : HalfEdge r) : opposite (opposite e) = e := by
  simp [opposite]

private def dualGraph {n r : ℕ} {V : Type*} (a : Incidence n r V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : HalfEdge r, a (.inr e) = u ∧ a (.inr (opposite e)) = v
  symm := by
    constructor
    rintro u v ⟨hne,e,hL,hR⟩
    exact ⟨hne.symm,opposite e,hR,by simpa only [opposite_opposite] using hL⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem dualGraph_reachable_of_cut_connected
    {n r : ℕ} (D : MulticurveCutData n r)
    (hD : D.ConnectedWithin Finset.univ) (u v : Fin D.components) :
    (dualGraph (multicurveIncidence D)).Reachable u v := by
  have h := hD.2 u (Finset.mem_univ u) v (Finset.mem_univ v)
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail x y hRun hStep ih =>
    have hxy : (dualGraph (multicurveIncidence D)).Reachable x y := by
      by_cases h : x = y
      · subst y
        exact SimpleGraph.Reachable.rfl
      · obtain ⟨_,_,e,he | he⟩ := hStep
        · exact SimpleGraph.Adj.reachable (G := dualGraph (multicurveIncidence D))
            ⟨h,(e,0),he.1,he.2⟩
        · exact SimpleGraph.Adj.reachable (G := dualGraph (multicurveIncidence D))
            ⟨h,(e,1),he.1,he.2⟩
    exact ih.trans hxy

private theorem dualGraphWalk_halfEdgePath
    {n r : ℕ} {V : Type*} (a : Incidence n r V) {u v : V}
    (p : (dualGraph a).Walk u v) : ∃ es, halfEdgePath a p.support es := by
  induction p with
  | nil => exact ⟨[],trivial⟩
  | @cons u v w h p ih =>
    obtain ⟨e,hL,hR⟩ := h.2
    obtain ⟨es,hes⟩ := ih
    refine ⟨e::es,?_⟩
    rw [SimpleGraph.Walk.support_cons,← SimpleGraph.Walk.cons_tail_support p]
    exact ⟨hL,hR,by rwa [SimpleGraph.Walk.cons_tail_support]⟩

/-- The actual finite cut incidence of trivalent pants admits a finite
sequence of cusp-side A-move incidences bringing any two distinct labelled
punctures into the same pants vertex. -/
theorem finite_cusp_slides_of_trivalent_connected_cut
    {n r : ℕ} (D : MulticurveCutData n r)
    (hD : D.ConnectedWithin Finset.univ)
    (hTri : ∀ v : Fin D.components, D.boundaryCount v = 3)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ b : Incidence n r (Fin D.components), Relation.ReflTransGen cuspSlide
      (multicurveIncidence D) b ∧ b (.inl i) = b (.inl j) := by
  let a := multicurveIncidence D
  let u := a (.inl i)
  let v := a (.inl j)
  obtain ⟨p,hPath⟩ := (dualGraph_reachable_of_cut_connected D hD u v).exists_isPath
  obtain ⟨es,hes⟩ := dualGraphWalk_halfEdgePath a p
  have hSupport : u :: p.support.tail = p.support := SimpleGraph.Walk.cons_tail_support p
  have hEnd := (List.getLast_congr (by simp) p.support_ne_nil hSupport).trans p.getLast_support
  exact finite_cusp_slides_along_pants_path a (multicurveIncidence_trivalent D hTri) i j hij
    u p.support.tail es rfl hEnd.symm (hSupport.symm ▸ hPath.support_nodup) (hSupport.symm ▸ hes)

private theorem cuspSlide_symm {n r : ℕ} {V : Type*} {a b : Incidence n r V}
    (h : cuspSlide a b) : cuspSlide b a := by
  classical
  obtain ⟨i,e,s,hLeft,hNe,hRight,hRt,rfl⟩ := h
  have hLt : s ≠ .inr e := by
    intro he
    exact hNe (hLeft.trans (hRight.symm.trans (congrArg a he)).symm)
  have hBoth (f : HalfEdge r) (hF : .inr f ≠ s) :
      swapSides a (.inl i) s (.inr f) = a (.inr f) :=
    swapSides_apply_other a (.inl i) s _ (by simp) hF
  have hSwap : swapSides (swapSides a (.inl i) s) (.inl i) s = a := by
    funext q
    simp [swapSides,Equiv.swap_apply_self]
  refine ⟨i,opposite e,s,?_ ,?_ ,?_ ,?_ ,hSwap.symm⟩
  · rw [swapSides_apply_self,hBoth _ hRt.symm,hRight]
  · rw [swapSides_apply_self,hBoth _ (by simpa only [opposite_opposite] using hLt.symm),
      opposite_opposite,hRight]
    exact (hLeft ▸ hNe).symm
  · rw [opposite_opposite,hBoth _ hLt.symm,show swapSides a (.inl i) s s = a (.inl i) by
      simp [swapSides],hLeft]
  · simpa only [opposite_opposite] using hLt

/-- An elementary slide chain can be traversed in the reverse order. -/
theorem cuspSlides_reverse {n r : ℕ} {V : Type*} {a b : Incidence n r V}
    (h : Relation.ReflTransGen cuspSlide a b) : Relation.ReflTransGen cuspSlide b a := by
  induction h with
  | refl => exact .refl
  | tail _ hMove ih => exact (Relation.ReflTransGen.single (cuspSlide_symm hMove)).trans ih

/-- Relabel only the original cusp slots; the entire edge incidence is kept. -/
def relabelCuspSlots {n r : ℕ} {V : Type*} (a : Incidence n r V) (σ : Equiv.Perm (Fin n)) :
    Incidence n r V := a ∘ Equiv.sumCongr σ (Equiv.refl (HalfEdge r))

private theorem cuspSlide_relabelCuspSlots {n r : ℕ} {V : Type*} {a b : Incidence n r V}
    (σ : Equiv.Perm (Fin n)) (h : cuspSlide a b) :
    cuspSlide (relabelCuspSlots a σ) (relabelCuspSlots b σ) := by
  classical
  obtain ⟨i,e,s,hLeft,hNe,hRight,hRt,rfl⟩ := h
  let E := Equiv.sumCongr σ (Equiv.refl (HalfEdge r))
  have hP : E (.inl (σ.symm i)) = .inl i := by simp [E]
  have hS : E (E.symm s) = s := E.apply_symm_apply s
  have hEdge (f : HalfEdge r) : E (.inr f) = .inr f := rfl
  refine ⟨σ.symm i,e,E.symm s,?_ ,?_ ,?_ ,?_ ,?_⟩
  · change a (E (.inl (σ.symm i))) = a (E (.inr e))
    rwa [hP,hEdge]
  · change a (E (.inl (σ.symm i))) ≠ a (E (.inr (opposite e)))
    rwa [hP,hEdge]
  · change a (E (E.symm s)) = a (E (.inr (opposite e)))
    rwa [hS,hEdge]
  · intro hs
    apply hRt
    simpa only [hS,hEdge] using congrArg E hs
  · funext q
    change a (Equiv.swap (.inl i) s (E q)) =
      a (E (Equiv.swap (.inl (σ.symm i)) (E.symm s) q))
    have hSwap (x y z : Slot n r) :
        Equiv.swap (E x) (E y) (E z) = E (Equiv.swap x y z) := by
      simp only [Equiv.swap_apply_def,E.injective.eq_iff]
      split_ifs <;> rfl
    calc
      _ = a (Equiv.swap (E (.inl (σ.symm i))) (E (E.symm s)) (E q)) := by rw [hP,hS]
      _ = _ := congrArg a (hSwap _ _ _)

/-- There is a finite sequence of elementary cusp-and-side incidences
representing any transposition. It walks along an actual simple cut path,
exchanges the two cusp labels in a single pants, then reverses the path. -/
theorem finite_cusp_slides_realize_boundary_transposition
    {n r : ℕ} (D : MulticurveCutData n r)
    (hD : D.ConnectedWithin Finset.univ)
    (hTri : ∀ v : Fin D.components, D.boundaryCount v = 3)
    (i j : Fin n) :
    Relation.ReflTransGen cuspSlide (multicurveIncidence D)
      (relabelCuspSlots (multicurveIncidence D) (Equiv.swap i j)) := by
  classical
  by_cases he : i = j
  · subst j
    rw [Equiv.swap_self]
    have hId : relabelCuspSlots (multicurveIncidence D) (Equiv.refl (Fin n)) =
        multicurveIncidence D := by funext p; cases p <;> rfl
    rw [hId]
  obtain ⟨b,hChain,hSame⟩ := finite_cusp_slides_of_trivalent_connected_cut D hD hTri i j he
  have hRel : relabelCuspSlots b (Equiv.swap i j) = b := by
    funext s
    rcases s with k | e
    · change b (.inl (Equiv.swap i j k)) = b (.inl k)
      by_cases hki : k = i
      · subst k
        simpa only [Equiv.swap_apply_left] using hSame.symm
      by_cases hkj : k = j
      · subst k
        simpa only [Equiv.swap_apply_right] using hSame
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    · rfl
  have hBack := cuspSlides_reverse hChain
  have hBack' := hBack.lift (fun a => relabelCuspSlots a (Equiv.swap i j))
    (fun _ _ hs => cuspSlide_relabelCuspSlots (Equiv.swap i j) hs)
  change Relation.ReflTransGen cuspSlide (relabelCuspSlots b (Equiv.swap i j))
    (relabelCuspSlots (multicurveIncidence D) (Equiv.swap i j)) at hBack'
  rw [hRel] at hBack'
  exact hChain.trans hBack'

private theorem relabelCuspSlots_mul {n r : ℕ} {V : Type*} (a : Incidence n r V)
    (ρ σ : Equiv.Perm (Fin n)) :
    relabelCuspSlots (relabelCuspSlots a ρ) σ = relabelCuspSlots a (ρ*σ) := by
  funext p
  cases p <;> rfl

/-- The complete finite cut graph allows every permutation of original
boundary labels to be achieved by elementary side incidences. -/
theorem finite_cusp_slides_realize_boundary_permutation
    {n r : ℕ} (D : MulticurveCutData n r)
    (hD : D.ConnectedWithin Finset.univ)
    (hTri : ∀ v : Fin D.components, D.boundaryCount v = 3)
    (σ : Equiv.Perm (Fin n)) :
    Relation.ReflTransGen cuspSlide (multicurveIncidence D)
      (relabelCuspSlots (multicurveIncidence D) σ) := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have hId : relabelCuspSlots (multicurveIncidence D) 1 = multicurveIncidence D := by
      funext p
      cases p <;> rfl
    rw [hId]
  | swap_mul σ i j hij ih =>
    have h := finite_cusp_slides_realize_boundary_transposition D hD hTri i j
    have h' := h.lift (fun a => relabelCuspSlots a σ)
      (fun _ _ hs => cuspSlide_relabelCuspSlots σ hs)
    change Relation.ReflTransGen cuspSlide (relabelCuspSlots (multicurveIncidence D) σ)
      (relabelCuspSlots (relabelCuspSlots (multicurveIncidence D) (Equiv.swap i j)) σ) at h'
    rw [relabelCuspSlots_mul] at h'
    exact ih.trans h'

#print axioms finite_cusp_slides_along_pants_path
#print axioms finite_cusp_slides_of_trivalent_connected_cut
#print axioms finite_cusp_slides_realize_boundary_transposition
#print axioms finite_cusp_slides_realize_boundary_permutation

end WP.V5.BoundaryRelabelProposal
