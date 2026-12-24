import Papers.WP.Proof.Critical.CutGraphData

/-! The exceptional genus-two fixed-type cuts have at most three physical cuffs. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.TypedCarrier
open WP WP.External WP.Critical.CutGraphData Finset
open scoped BigOperators

/-- Before any WP twist identity, the closed genus-two cut with an actual
stable exterior has exactly two components. Each is a pair of pants or a
one-holed torus, and the number of physical edges is between one and three. -/
theorem closed_genus_two_proper_carrier_cut {r : ℕ} (D : MulticurveCutData 0 r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (he : (∑ c, D.genus c) + r + 1 = 2 + D.components)
    (hExt : 1 < D.components) :
    D.components = 2 ∧ 1 ≤ r ∧ r ≤ 3 ∧
      ∀ c, (D.genus c = 0 ∧ D.boundaryCount c = 3) ∨
        (D.genus c = 1 ∧ D.boundaryCount c = 1) := by
  classical
  let m (c : Fin D.components) := WP.complexity (D.genus c) (D.boundaryCount c)
  have hm (c : Fin D.components) : 1 ≤ m c := by
    have h := hs c
    unfold Stable at h
    unfold m WP.complexity
    omega
  have hsum : (∑ c, m c) = 2 := (sum_complexity D hs he).trans (by decide)
  have hCard : D.components ≤ 2 := by
    calc
      _ = ∑ _ : Fin D.components, (1 : ℕ) := by simp
      _ ≤ ∑ c, m c := Finset.sum_le_sum (fun c _ => hm c)
      _ = _ := hsum
  have hC : D.components = 2 := by omega
  let e : Fin 2 ≃ Fin D.components := (finCongr hC).symm
  have htwo : m (e 0) + m (e 1) = 2 := by
    simpa only [Fin.sum_univ_two, Function.comp_apply] using (Equiv.sum_comp e m).trans hsum
  have hValues : ∀ i : Fin 2, m (e i) = 1 := by
    have h₀ := hm (e 0)
    have h₁ := hm (e 1)
    exact Fin.forall_fin_two.2 ⟨by omega,by omega⟩
  have hEach (c : Fin D.components) : m c = 1 := by
    obtain ⟨i,rfl⟩ := e.surjective c
    exact hValues i
  have hTopo (c : Fin D.components) :
      (D.genus c = 0 ∧ D.boundaryCount c = 3) ∨
        (D.genus c = 1 ∧ D.boundaryCount c = 1) := by
    have h := hEach c
    unfold m WP.complexity at h
    omega
  have hGen (c : Fin D.components) : D.genus c ≤ 1 := by
    rcases hTopo c with h | h <;> omega
  have hGSum : (∑ c, D.genus c) ≤ 2 := by
    calc
      _ ≤ ∑ _ : Fin D.components, (1 : ℕ) := Finset.sum_le_sum (fun c _ => hGen c)
      _ = 2 := by simp [hC]
  exact ⟨hC,by omega,by omega,hTopo⟩


private def closedLoopEdges {r : ℕ} (D : MulticurveCutData 0 r) : Finset (Fin r) :=
  univ.filter fun e => D.edgeVertex (e,0) = D.edgeVertex (e,1)

private theorem closed_boundaryCount_as_incidence {r : ℕ} (D : MulticurveCutData 0 r)
    (c : Fin D.components) (hRoot : ∀ e : Fin r, ∃ j : Fin 2, D.edgeVertex (e,j) = c) :
    D.boundaryCount c = r + (closedLoopEdges D).card := by
  classical
  let E : D.Boundary c ≃ Σ e : Fin r, {j : Fin 2 // D.edgeVertex (e,j) = c} :=
    { toFun := fun p => match p with
        | .inl i => Fin.elim0 i.val
        | .inr ⟨⟨e,j⟩,hj⟩ => ⟨e,j,hj⟩
      invFun := fun p => .inr ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := by rintro (⟨i,_⟩ | ⟨⟨e,j⟩,h⟩)
                     · exact Fin.elim0 i
                     · rfl
      right_inv := by rintro ⟨e,j,h⟩; rfl }
  unfold MulticurveCutData.boundaryCount
  rw [Fintype.card_congr E, Fintype.card_sigma]
  have hLocal (e : Fin r) : Fintype.card {j : Fin 2 // D.edgeVertex (e,j) = c} =
      1 + if e ∈ closedLoopEdges D then 1 else 0 := by
    let J := univ.filter fun j : Fin 2 => D.edgeVertex (e,j) = c
    have hCard : Fintype.card {j : Fin 2 // D.edgeVertex (e,j) = c} = J.card := by
      simpa only [J] using Fintype.card_subtype (fun j : Fin 2 => D.edgeVertex (e,j) = c)
    obtain ⟨j,hj⟩ := hRoot e
    have hJCases : j = 0 ∨ j = 1 := by omega
    rw [hCard]
    by_cases h : D.edgeVertex (e,0) = D.edgeVertex (e,1)
    · have h0 : D.edgeVertex (e,0) = c := by
        rcases hJCases with rfl | rfl
        · exact hj
        · exact h.trans hj
      have h1 : D.edgeVertex (e,1) = c := h.symm.trans h0
      have hJ : J = univ := by
        ext i
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [J,h0]
        · simp [J,h1]
      simp [hJ,closedLoopEdges,h]
    · have hJ : J = {j} := by
        ext i
        have hICases : i = 0 ∨ i = 1 := by omega
        rcases hJCases with rfl | rfl
        · have h1 : D.edgeVertex (e,1) ≠ c := fun h1 => h (hj.trans h1.symm)
          rcases hICases with rfl | rfl <;> simp [J,hj,h1]
        · have h0 : D.edgeVertex (e,0) ≠ c := fun h0 => h (h0.trans hj.symm)
          rcases hICases with rfl | rfl <;> simp [J,hj,h0]
      simp [hJ,closedLoopEdges,h]
  simp_rw [hLocal, sum_add_distrib]
  simp

private theorem closed_connected_has_crossing {r : ℕ} (D : MulticurveCutData 0 r)
    (hD : D.components = 2) (hConn : D.ConnectedWithin univ) :
    ∃ e : Fin r, D.edgeVertex (e,0) ≠ D.edgeVertex (e,1) := by
  by_contra h
  push Not at h
  let E : Fin D.components ≃ Fin 2 := finCongr hD
  have hneq : E.symm 0 ≠ E.symm 1 := fun he => by simpa using congrArg E he
  have hOnly {a b : Fin D.components}
      (p : Relation.ReflTransGen (D.AdjacentWithin univ) a b) : a = b := by
    induction p with
    | refl => rfl
    | tail p a ih =>
        obtain ⟨_,_,e,he | he⟩ := a
        · exact ih.trans (he.1.symm.trans ((h e).trans he.2))
        · exact ih.trans (he.1.symm.trans ((h e).symm.trans he.2))
  exact hneq (hOnly (hConn.2 (E.symm 0) (mem_univ _) (E.symm 1) (mem_univ _)))


private theorem orientationIndex_two_of_two_flips {r : ℕ} (D : MulticurveCutData 0 r)
    (b₀ b₁ : Fin r → Bool) (hneq : b₀ ≠ b₁)
    (h₀ : D.FlipPreserves b₀) (h₁ : D.FlipPreserves b₁)
    (hOnly : ∀ b, D.FlipPreserves b → b = b₀ ∨ b = b₁) :
    D.orientationStabilizerIndex = 2 := by
  let f : Bool → {b : Fin r → Bool // D.FlipPreserves b} :=
    fun b => if b then ⟨b₁,h₁⟩ else ⟨b₀,h₀⟩
  have hi : Function.Injective f := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (hneq (congrArg Subtype.val h))
    · exact False.elim (hneq (congrArg Subtype.val h).symm)
    · rfl
  have hs : Function.Surjective f := by
    intro b
    rcases hOnly b.val b.property with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩
  rw [MulticurveCutData.orientationStabilizerIndex,
    Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩).symm]
  simp [Nat.card_eq_fintype_card]


private theorem two_vertices_exhaust {m : ℕ} (hm : m = 2) (a b : Fin m) (hab : a ≠ b)
    (c : Fin m) : c = a ∨ c = b := by
  subst m
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [or_comm]

private theorem perm_identity_if_fixes_vertex {m : ℕ} (hm : m = 2)
    (v : Equiv.Perm (Fin m)) (a : Fin m) (ha : v a = a) : ∀ c, v c = c := by
  intro c
  by_cases h : c = a
  · exact h.symm ▸ ha
  · rcases two_vertices_exhaust hm c a h (v c) with hc | hc
    · exact hc
    · exact (h (v.injective (hc.trans ha.symm))).elim

private theorem closed_index_of_no_loops {r : ℕ} (D : MulticurveCutData 0 r)
    (hD : D.components = 2) (hr : 0 < r) (hGenus : ∀ a b, D.genus a = D.genus b)
    (hCross : ∀ e : Fin r, D.edgeVertex (e,0) ≠ D.edgeVertex (e,1)) :
    D.orientationStabilizerIndex = 2 := by
  classical
  let V : Fin D.components ≃ Fin 2 := finCongr hD
  let a := V.symm 0
  let b := V.symm 1
  have hab : a ≠ b := fun h => by simpa [a,b] using congrArg V h
  let v := Equiv.swap a b
  have hSwap (x y : Fin D.components) (hne : x ≠ y) : v x = y := by
    rcases two_vertices_exhaust hD a b hab x with rfl | rfl
    · rcases two_vertices_exhaust hD a b hab y with rfl | rfl
      · exact (hne rfl).elim
      · exact Equiv.swap_apply_left _ _
    · rcases two_vertices_exhaust hD a b hab y with rfl | rfl
      · exact Equiv.swap_apply_right _ _
      · exact (hne rfl).elim
  apply orientationIndex_two_of_two_flips D (fun _ => false) (fun _ => true)
  · intro h
    have he := congrFun h (⟨0,hr⟩ : Fin r)
    cases he
  · exact ⟨Equiv.refl _,by simp,by simp,by simp⟩
  · refine ⟨v,fun c => hGenus _ _,fun i => i.elim0,?_⟩
    intro e j
    apply hSwap
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hCross e
    · exact (hCross e).symm
  · intro f hf
    obtain ⟨w,_,_,hAct⟩ := hf
    by_cases ha : w a = a
    · left
      funext e
      cases h : f e
      · rfl
      · have hId := perm_identity_if_fixes_vertex hD w a ha
        exact False.elim ((hCross e) (by simpa [h,hId] using hAct e 0))
    · right
      have hMove (x : Fin D.components) : w x ≠ x := by
        intro h
        exact ha (perm_identity_if_fixes_vertex hD w x h a)
      funext e
      cases h : f e
      · exact False.elim (hMove _ (by simpa [h] using hAct e 0))
      · rfl

private theorem closed_index_of_unique_loop {r : ℕ} (D : MulticurveCutData 0 r)
    (hD : D.components = 2) (e₀ : Fin r)
    (hLoop : ∀ e, (D.edgeVertex (e, 0) = D.edgeVertex (e, 1)) ↔ e = e₀) :
    D.orientationStabilizerIndex = 2 := by
  classical
  let b₁ (e : Fin r) := decide (e = e₀)
  have h₀ := (hLoop e₀).mpr rfl
  apply orientationIndex_two_of_two_flips D (fun _ => false) b₁
  · intro h
    have he := congrFun h e₀
    simp [b₁] at he
  · exact ⟨Equiv.refl _,by simp,by simp,by simp⟩
  · refine ⟨Equiv.refl _,by simp,by simp,?_⟩
    intro e j
    by_cases he : e = e₀
    · subst e
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simpa [b₁] using h₀
      · simpa [b₁] using h₀.symm
    · simp [b₁,he]
  · intro f hf
    obtain ⟨v,_,_,hAct⟩ := hf
    have hv : v (D.edgeVertex (e₀,0)) = D.edgeVertex (e₀,0) := by
      cases h : f e₀
      · simpa [h] using hAct e₀ 0
      · simpa [h,h₀] using hAct e₀ 0
    have hId := perm_identity_if_fixes_vertex hD v _ hv
    have hFixed (e : Fin r) (he : e ≠ e₀) : f e = false := by
      cases h : f e
      · rfl
      · exact False.elim (he ((hLoop e).mp (by simpa [h,hId] using hAct e 0)))
    cases he₀ : f e₀
    · left
      funext e
      by_cases h : e = e₀
      · exact h.symm ▸ he₀
      · exact hFixed e h
    · right
      funext e
      by_cases h : e = e₀
      · subst e
        simp [b₁,he₀]
      · simp [b₁,h,hFixed e h]

/-- The actual carriers in closed genus two have exactly two side
assignments. Each edge touches the selected carrier. This excludes the
three-edge graph with a self-gluing on each side. -/
theorem closed_genus_two_rooted_carrier_cases {r : ℕ} (D : MulticurveCutData 0 r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (he : (∑ c, D.genus c) + r + 1 = 2 + D.components)
    (hExt : 1 < D.components) (hConn : D.ConnectedWithin univ)
    (c : Fin D.components) (hRoot : ∀ e : Fin r, ∃ j : Fin 2, D.edgeVertex (e,j) = c) :
    D.orientationStabilizerIndex = 2 ∧
      ((r = 1 ∧ (∀ a, D.genus a = 1) ∧ ∀ e, D.edgeVertex (e,0) ≠ D.edgeVertex (e,1)) ∨
       (r = 2 ∧ D.genus c = 0 ∧ (∀ a ≠ c, D.genus a = 1) ∧
         ∃! e, D.edgeVertex (e,0) = D.edgeVertex (e,1)) ∨
       (r = 3 ∧ (∀ a, D.genus a = 0) ∧ ∀ e, D.edgeVertex (e,0) ≠ D.edgeVertex (e,1))) := by
  classical
  obtain ⟨hD,hr₀,hr₁,hTopo⟩ := closed_genus_two_proper_carrier_cut D hs he hExt
  have hDeg := closed_boundaryCount_as_incidence D c hRoot
  let L := closedLoopEdges D
  have hDeg' : D.boundaryCount c = r + L.card := hDeg
  obtain ⟨cross,hCross⟩ := closed_connected_has_crossing D hD hConn
  have hMiss : cross ∉ L := by simpa [L,closedLoopEdges] using hCross
  have hCardLt : L.card < r := by
    have hSS : L ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,fun h => hMiss (h.symm ▸ mem_univ _)⟩
    simpa using card_lt_card hSS
  have hGSum (a b : Fin D.components) (hneq : a ≠ b) :
      D.genus a + D.genus b + r = 3 := by
    have hU : (univ : Finset (Fin D.components)) = {a,b} := by
      ext x
      simp only [mem_univ,mem_insert,mem_singleton,true_iff]
      exact two_vertices_exhaust hD a b hneq x
    have hE := he
    rw [hU, sum_insert (by simpa using hneq), sum_singleton, hD] at hE
    omega
  have hOther (a : Fin D.components) : ∃ b, a ≠ b := by
    let V : Fin D.components ≃ Fin 2 := finCongr hD
    refine ⟨V.symm (V a).rev,?_⟩
    intro h
    have hE : V a = (V a).rev := by simpa using congrArg V h
    have hCases : V a = 0 ∨ V a = 1 := by omega
    rcases hCases with h | h <;> simp [h] at hE
  have hgBound (a : Fin D.components) : D.genus a ≤ 1 := by
    rcases hTopo a with h | h <;> omega
  by_cases hL : L.Nonempty
  · have hLPos := card_pos.mpr hL
    have hc₀ : D.genus c = 0 := by rcases hTopo c with h | h <;> omega
    have hr : r = 2 := by rcases hTopo c with h | h <;> omega
    have hL1 : L.card = 1 := by rcases hTopo c with h | h <;> omega
    obtain ⟨e₀,he₀⟩ := card_eq_one.mp hL1
    have hLoop (e : Fin r) : D.edgeVertex (e,0) = D.edgeVertex (e,1) ↔ e = e₀ := by
      have hm : (D.edgeVertex (e,0) = D.edgeVertex (e,1)) ↔ e ∈ L := by
        simp [L,closedLoopEdges]
      exact hm.trans (by rw [he₀,mem_singleton])
    refine ⟨closed_index_of_unique_loop D hD e₀ hLoop,Or.inr (Or.inl ⟨hr,hc₀,?_,?_⟩)⟩
    · intro a ha
      have h := hGSum a c ha
      omega
    · exact ⟨e₀,(hLoop e₀).mpr rfl,fun e h => (hLoop e).mp h⟩
  · have hL0 : L.card = 0 := by simp [not_nonempty_iff_eq_empty.mp hL]
    have hAllCross (e : Fin r) : D.edgeVertex (e,0) ≠ D.edgeVertex (e,1) :=
      fun h => hL ⟨e,by simp [L,closedLoopEdges,h]⟩
    have hR : r = 1 ∨ r = 3 := by rcases hTopo c with h | h <;> omega
    rcases hR with hr | hr
    · have hGenus (a : Fin D.components) : D.genus a = 1 := by
        obtain ⟨b,hab⟩ := hOther a
        have h := hGSum a b hab
        have ha := hgBound a
        have hb := hgBound b
        omega
      exact ⟨closed_index_of_no_loops D hD hr₀ (fun a b => (hGenus a).trans (hGenus b).symm)
        hAllCross,Or.inl ⟨hr,hGenus,hAllCross⟩⟩
    · have hGenus (a : Fin D.components) : D.genus a = 0 := by
        obtain ⟨b,hab⟩ := hOther a
        have h := hGSum a b hab
        omega
      exact ⟨closed_index_of_no_loops D hD hr₀ (fun a b => (hGenus a).trans (hGenus b).symm)
        hAllCross,Or.inr (Or.inr ⟨hr,hGenus,hAllCross⟩)⟩

end WP.V5.Spectral.TypedCarrier
