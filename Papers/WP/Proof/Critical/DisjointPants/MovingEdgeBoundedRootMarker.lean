import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRefinedComponent
import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! The exact old/new incidence count of a bounded physical collision root.
Once the Euler bound holds on that root, planarity and the non-pants
alternative follow from the actual finite cut and its original gluing. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open Set Finset WP WP.External WP.Critical WP.V5.Stage1.TrueCutExpectation
open scoped BigOperators Classical

/-- Each newly added physical cuff contributes one incidence at the actual
root, and contributes a second incidence exactly when it is a loop at that
root. The formula retains both sides of a coincident tightened cuff. -/
theorem moving_edge_new_half_side_card_eq_edges_add_loops
    {n r q : ℕ} (D : MulticurveCutData n r)
    (ι : Fin q ↪ Fin r) (v : Fin D.components)
    (hNew : ∀ e ∉ range ι, ∃ s : Fin 2, D.edgeVertex (e,s) = v) :
    Fintype.card {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = v} =
      (univ.filter (fun e : Fin r => e ∉ range ι)).card +
      (univ.filter (fun e : Fin r => e ∉ range ι ∧
        D.edgeVertex (e,0) = v ∧ D.edgeVertex (e,1) = v)).card := by
  let F := univ.filter (fun e : Fin r => e ∉ range ι)
  let A := univ.filter (fun e : Fin r => e ∉ range ι ∧ D.edgeVertex (e,0) = v)
  let B := univ.filter (fun e : Fin r => e ∉ range ι ∧ D.edgeVertex (e,1) = v)
  let L := univ.filter (fun e : Fin r => e ∉ range ι ∧
    D.edgeVertex (e,0) = v ∧ D.edgeVertex (e,1) = v)
  let N := {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = v}
  have hA (e : Fin r) : e ∈ A ↔ e ∉ range ι ∧ D.edgeVertex (e,0) = v := by simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have hB (e : Fin r) : e ∈ B ↔ e ∉ range ι ∧ D.edgeVertex (e,1) = v := by simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
  let f : N ≃ (A ⊕ B) := {
    toFun := fun s =>
      if hs : s.val.2 = 0 then
        .inl ⟨s.val.1,(hA _).mpr ⟨s.property.1,by
          have he := s.property.2
          rw [← hs]
          exact he⟩⟩
      else
        .inr ⟨s.val.1,(hB _).mpr ⟨s.property.1,by
          have he := s.property.2
          have hOne : s.val.2 = 1 := by omega
          rw [← hOne]
          exact he⟩⟩
    invFun := fun s => match s with
      | .inl e => ⟨(e.val,0),(hA _).mp e.property⟩
      | .inr e => ⟨(e.val,1),(hB _).mp e.property⟩
    left_inv := by
      rintro ⟨⟨e,b⟩,he,hb⟩
      fin_cases b <;> rfl
    right_inv := by
      rintro (e | e) <;> rfl }
  have hCover : A ∪ B = F := by
    ext e
    simp only [Finset.mem_union,hA,hB,F,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun h => h.elim And.left And.left,fun he => ?_⟩
    obtain ⟨s,hs⟩ := hNew e he
    fin_cases s
    · exact Or.inl ⟨he,hs⟩
    · exact Or.inr ⟨he,hs⟩
  have hIntersect : A ∩ B = L := by
    ext e
    simp only [Finset.mem_inter,hA,hB,L,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  change Fintype.card N = F.card + L.card
  rw [Fintype.card_congr f,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,
    ← Finset.card_union_add_card_inter,hCover,hIntersect]

/-- In a cut gluing with no forgotten slots, every fine component has the
genus of its actual old component. The proof preserves the actual fibre. -/
private theorem genus_eq_without_forgotten_slots
    {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E)
    (hAll : ∀ e, e ∈ range ι) (v : Fin D.components) : D.genus v = E.genus (R.vertexMap v) := by
  have hSingle (w : Fin D.components) (hw : R.vertexMap w = R.vertexMap v) : w = v := by
    have h := R.fiber_connected v w hw.symm
    induction h with
    | refl => rfl
    | tail _ hAdjacent _ =>
      obtain ⟨e,he,_⟩ := hAdjacent
      exact (he (hAll e)).elim
  have hFibre : (univ.filter (fun w : Fin D.components => R.vertexMap w = R.vertexMap v)) = {v} := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hSingle w,fun h => h ▸ rfl⟩
  have hEmpty : (univ.filter (fun e : Fin r => e ∉ range ι ∧
      R.vertexMap (D.edgeVertex (e,0)) = R.vertexMap v)) = ∅ := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
    exact iff_false_intro (fun h => h.1 (hAll e))
  have he := R.genus_euler (R.vertexMap v)
  rw [hFibre,hEmpty] at he
  simp only [Finset.card_singleton,Finset.sum_singleton,Finset.card_empty,add_zero] at he
  omega

private theorem exists_new_slot_of_euler_cap
    {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E) (v : Fin D.components) (K : ℕ)
    (hGap : K+2 < 2*E.genus (R.vertexMap v))
    (hCap : complexity (D.genus v) (D.boundaryCount v) ≤ K) :
    ∃ e : Fin r, e ∉ range ι := by
  by_contra! hAll
  have h := genus_eq_without_forgotten_slots R hAll v
  unfold complexity at hCap
  omega

/-- The ambient (K.12) marker needs only a fixed Euler bound at the same
actual root with one retained and every new physical cuff incidence. Once
the old complement genus exceeds the cap, the root has at least two
distinct physical half-sides. -/
theorem moving_edge_ambient_root_of_bounded_euler
    {n r q : ℕ} (D : MulticurveCutData n r) (E : MulticurveCutData n q)
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E) (v : Fin D.components) (K : ℕ)
    (hGap : K+2 < 2*E.genus (R.vertexMap v))
    (hCap : complexity (D.genus v) (D.boundaryCount v) ≤ K)
    (j : Fin q) (b : Fin 2) (hOld : D.edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ s : Fin 2, D.edgeVertex (e,s) = v) :
    Nonempty (NumericBadRoot D K) := by
  obtain ⟨e,he⟩ := exists_new_slot_of_euler_cap R v K hGap hCap
  obtain ⟨b',hb'⟩ := hNew e he
  have hNe : (ι j,b) ≠ (e,b') := fun h => he ⟨j,congrArg Prod.fst h⟩
  have hDegree : 1 < CutGraphData.degree D v := by
    change 1 < Fintype.card {s : Fin r × Fin 2 // D.edgeVertex s = v}
    exact Fintype.one_lt_card_iff.mpr
      ⟨⟨(ι j,b),hOld⟩,⟨(e,b'),hb'⟩,fun h => hNe (congrArg Subtype.val h)⟩
  refine ⟨⟨v,?_,fun h => ?_⟩⟩
  · exact_mod_cast hCap
  · exact hDegree.ne' h.2.2

/-- For the very same physical collision root as the retained old half-side,
a negative Euler bound of one implies the degree-two or labelled-leaf
alternatives. A missing new cuff would leave the whole higher-genus old
component. Once one new cuff exists, the two distinct physical incidences
force genus zero and exactly three ends by stability. -/
theorem moving_edge_bounded_actual_root_marker
    {n r q : ℕ} (D : MulticurveCutData n r) (E : MulticurveCutData n q)
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E)
    (v : Fin D.components) (hOldGenus : 2 ≤ E.genus (R.vertexMap v))
    (hStable : Stable (D.genus v) (D.boundaryCount v))
    (hEuler : complexity (D.genus v) (D.boundaryCount v) ≤ 1)
    (j : Fin q) (b : Fin 2) (hOld : D.edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ s : Fin 2, D.edgeVertex (e,s) = v) :
    D.genus v = 0 ∧ D.boundaryCount v = 3 ∧
      (let newSides := Fintype.card {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = v}
       newSides = 1 ∨ newSides = 2) ∧ Nonempty (NumericBadRoot D 1) := by
  obtain ⟨e,he⟩ := exists_new_slot_of_euler_cap R v 1 (by omega) hEuler
  obtain ⟨s,hs⟩ := hNew e he
  let N := {p : Fin r × Fin 2 // p.1 ∉ range ι ∧ D.edgeVertex p = v}
  let A := {p : Fin r × Fin 2 // D.edgeVertex p = v}
  let f : Option N → A := fun p => match p with
    | none => ⟨(ι j,b),hOld⟩
    | some x => ⟨x.val,x.property.2⟩
  have hf : Function.Injective f := by
    intro x y hh
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        have h := congrArg (fun a : A => a.val.1) hh
        exact (y.property.1 ⟨j,h⟩).elim
    | some x =>
      cases y with
      | none =>
        have h := congrArg (fun a : A => a.val.1) hh
        exact (x.property.1 ⟨j,h.symm⟩).elim
      | some y =>
        exact congrArg some (Subtype.ext (congrArg (fun a : A => a.val) hh))
  have hMinimum : 1 ≤ Fintype.card N :=
    @Fintype.card_pos _ _ ⟨⟨(e,s),he,hs⟩⟩
  have hCount : Fintype.card N + 1 ≤ CutGraphData.degree D v := by
    change Fintype.card N + 1 ≤ Fintype.card A
    simpa only [Fintype.card_option] using Fintype.card_le_of_injective f hf
  have hBoundary := CutGraphData.boundaryCount_eq D v
  have hGenus : D.genus v = 0 := by
    unfold complexity at hEuler
    omega
  have hThree : D.boundaryCount v = 3 := by
    unfold Stable at hStable
    unfold complexity at hEuler
    omega
  have hNe : (ι j,b) ≠ (e,s) := fun h => he ⟨j,congrArg Prod.fst h⟩
  refine ⟨hGenus,hThree,?_,complex_witness_of_planar_three_boundary_two_sides D v hGenus hThree hOld hs hNe⟩
  change Fintype.card N = 1 ∨ Fintype.card N = 2
  omega

/-- The same bounded root supplies both the ambient (K.12) marker and the
complement (K.11) planar degree-two or specified-old-end witness. The
specified old end is the literal retained cuff label `j`, with its recorded
side flip, in the original complement boundary vector. -/
theorem moving_edge_bounded_actual_root_conditional_marker
    {n r q : ℕ} (D : MulticurveCutData n r) (E : MulticurveCutData n q)
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E)
    (v : Fin D.components) (hOldGenus : 2 ≤ E.genus (R.vertexMap v))
    (hStable : Stable (D.genus v) (D.boundaryCount v))
    (hEuler : complexity (D.genus v) (D.boundaryCount v) ≤ 1)
    (j : Fin q) (b : Fin 2) (hOld : D.edgeVertex (ι j,b) = v)
    (hNew : ∀ e ∉ range ι, ∃ t : Fin 2, D.edgeVertex (e,t) = v) :
    let c := R.vertexMap v
    let Q := RefinedComponent.descriptor R c
    Nonempty (NumericBadRoot D 1) ∧
    ∃ a : Fin Q.components, RefinedComponent.fineVertex R c a = v ∧ Q.genus a = 0 ∧
      Q.boundaryCount a = 3 ∧
      (CutGraphData.degree Q a = 2 ∨ CutGraphData.degree Q a = 1 ∧
        ∃ s : {p : Fin q × Fin 2 // E.edgeVertex p = c}, s.val.1 = j ∧
          Q.cuspVertex ((Fintype.equivFin (E.Boundary c)) (Sum.inr s)) = a) := by
  dsimp only
  let c := R.vertexMap v
  let Q := RefinedComponent.descriptor R c
  let F := (Fintype.equivFin (RefinedComponent.Vertex R c)).symm
  let a : Fin Q.components := F.symm ⟨v,rfl⟩
  have hA : RefinedComponent.fineVertex R c a = v :=
    congrArg Subtype.val (F.apply_symm_apply (⟨v,rfl⟩ : RefinedComponent.Vertex R c))
  obtain ⟨hGenus,hBoundary,hCard,hMarker⟩ :=
    moving_edge_bounded_actual_root_marker D E R v hOldGenus hStable hEuler j b hOld hNew
  refine ⟨hMarker,a,hA,?_,?_,?_⟩
  · change D.genus (RefinedComponent.fineVertex R c a) = 0
    exact hA.symm ▸ hGenus
  · have h := Fintype.card_congr (RefinedComponent.boundaryEquiv R c a)
    change Q.boundaryCount a = D.boundaryCount (RefinedComponent.fineVertex R c a) at h
    exact h.trans (hA.symm ▸ hBoundary)
  · have hDegree : CutGraphData.degree Q a =
        Fintype.card {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = v} := by
      change Fintype.card {p : Fin (Fintype.card (RefinedComponent.Edge R c)) × Fin 2 //
          Q.edgeVertex p = a} = _
      rw [Fintype.card_congr (RefinedComponent.forgottenHalfSideEquiv R c a),hA]
    obtain hOne | hTwo := hCard
    · refine Or.inr ⟨hDegree.trans hOne,?_⟩
      let b₀ := if R.flip j then b.rev else b
      have hFlip : (if R.flip j then b₀.rev else b₀) = b := by
        cases hh : R.flip j <;> simp [b₀,hh]
      have hE : E.edgeVertex (j,b₀) = c := by
        rw [R.edge_eq j b₀,hFlip,hOld]
      let p : {p : Fin q × Fin 2 // E.edgeVertex p = c} := ⟨(j,b₀),hE⟩
      refine ⟨p,rfl,(RefinedComponent.descriptor_retained_half_side_is_marked_end_iff R c a p).mpr ?_⟩
      change D.edgeVertex (ι j, if R.flip j then b₀.rev else b₀) = RefinedComponent.fineVertex R c a
      rw [hFlip,hA]
      exact hOld
    · exact Or.inl (hDegree.trans hTwo)

end WP.V5.Critical.DisjointPants
