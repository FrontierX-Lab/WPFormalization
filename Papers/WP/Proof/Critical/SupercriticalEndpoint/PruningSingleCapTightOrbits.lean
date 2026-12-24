import Papers.WP.Proof.Tight.SeparatingOrbitData

/-! The rank-one orbit census on a genus-zero cap with all ends protected.
The physical outer cuff gives a distinguished component of the cut. -/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment
open WP.External WP.Critical WP.TightSeparating

/-- The original cusp labels on the side away from the outer cuff determine
the cut graph. The protected boundary at label zero belongs to the root. -/
abbrev capSingleCutData {k : ℕ} (S : Finset (Fin k)) : MulticurveCutData (k+1) 1 where
  components := 2
  genus := fun _ => 0
  cuspVertex := Fin.cases 0 (fun i => if i ∈ S then 1 else 0)
  edgeVertex := Prod.snd

private theorem capSingleCutData_connected {k : ℕ} (S : Finset (Fin k)) :
    (capSingleCutData S).ConnectedWithin univ := by
  refine ⟨⟨0,mem_univ _⟩,?_⟩
  intro a ha b hb
  fin_cases a <;> fin_cases b
  · exact .refl
  · exact .single ⟨ha,hb,0,Or.inl ⟨rfl,rfl⟩⟩
  · exact .single ⟨ha,hb,0,Or.inr ⟨rfl,rfl⟩⟩
  · exact .refl

private theorem capSingleCutData_cuspCount_root {k : ℕ} (S : Finset (Fin k)) :
    CutGraphData.cuspCount (capSingleCutData S) 0 = k-S.card+1 := by
  unfold CutGraphData.cuspCount
  have hS (j : Fin k) (h : (capSingleCutData S).cuspVertex j.succ = 0) : j ∈ Sᶜ := by
    apply mem_compl.mpr
    change (if j ∈ S then (1 : Fin 2) else 0) = 0 at h
    split at h <;> simp_all
  let e : {i : Fin (k+1) // (capSingleCutData S).cuspVertex i = 0} ≃
      Option ({j : Fin k // j ∈ Sᶜ}) :=
    { toFun := fun i => (Fin.cases (motive := fun x =>
          (capSingleCutData S).cuspVertex x = 0 → Option ({j : Fin k // j ∈ Sᶜ}))
        (fun _ => none) (fun j h => some ⟨j,hS j h⟩) i.val) i.property
      invFun := fun j => j.elim ⟨0,rfl⟩ (fun i => ⟨i.val.succ,by
        have hi : i.val ∉ S := mem_compl.mp i.property
        simp [capSingleCutData,hi]⟩)
      left_inv := by
        rintro ⟨i,hi⟩
        revert hi
        refine Fin.cases ?_ ?_ i
        · intro _
          rfl
        · intro j _
          rfl
      right_inv := by rintro (_|⟨i,hi⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_coe, card_compl,
    Fintype.card_fin]

private theorem capSingleCutData_cuspCount_leaf {k : ℕ} (S : Finset (Fin k)) :
    CutGraphData.cuspCount (capSingleCutData S) 1 = S.card := by
  unfold CutGraphData.cuspCount
  let e : S ≃ {i : Fin (k+1) // (capSingleCutData S).cuspVertex i = 1} :=
    { toFun := fun i => ⟨i.val.succ,by simp [capSingleCutData,i.property]⟩
      invFun := fun i => (Fin.cases (motive := fun x =>
          (capSingleCutData S).cuspVertex x = 1 → S)
        (fun h => False.elim (by exact (by decide : (0 : Fin 2) ≠ 1) h))
        (fun j h => ⟨j,by
          change (if j ∈ S then (1 : Fin 2) else 0) = 1 at h
          split at h <;> simp_all⟩) i.val) i.property
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i,hi⟩
        revert hi
        refine Fin.cases ?_ ?_ i
        · intro h
          exact False.elim (by exact (by decide : (0 : Fin 2) ≠ 1) h)
        · intro j _
          rfl }
  rw [← Fintype.card_congr e, Fintype.card_coe]

private theorem capSingleCutData_degree {k : ℕ} (S : Finset (Fin k)) (c : Fin 2) :
    CutGraphData.degree (capSingleCutData S) c = 1 := by
  unfold CutGraphData.degree
  let equiv : {e : Fin 1 × Fin 2 // (capSingleCutData S).edgeVertex e = c} ≃ Fin 1 :=
    { toFun := fun e => e.val.1
      invFun := fun i => ⟨(i,c),rfl⟩
      left_inv := fun e => Subtype.ext (Prod.ext rfl e.property.symm)
      right_inv := fun _ => rfl }
  change Fintype.card {e : Fin 1 × Fin 2 // (capSingleCutData S).edgeVertex e = c} = 1
  rw [Fintype.card_congr equiv, Fintype.card_fin]

theorem capSingleCutData_boundaries {k : ℕ} (S : Finset (Fin k)) :
    (capSingleCutData S).boundaryCount 0 = k-S.card+2 ∧
    (capSingleCutData S).boundaryCount 1 = S.card+1 := by
  rw [CutGraphData.boundaryCount_eq, CutGraphData.boundaryCount_eq,
    capSingleCutData_cuspCount_root, capSingleCutData_cuspCount_leaf,
    capSingleCutData_degree, capSingleCutData_degree]
  exact ⟨rfl,rfl⟩

private theorem capSingleCutData_isomorphic_subset_eq {k : ℕ}
    {S T : Finset (Fin k)}
    (f : (capSingleCutData S).Isomorphism (capSingleCutData T)) : S = T := by
  have h0 : f.vertexEquiv 0 = 0 := f.cusp_eq 0
  have h1 : f.vertexEquiv 1 = 1 := by
    have hn : f.vertexEquiv 1 ≠ 0 := by
      rw [← h0]
      exact f.vertexEquiv.injective.ne (by decide : (1 : Fin 2) ≠ 0)
    exact Fin.eq_one_of_ne_zero _ hn
  ext i
  have h := f.cusp_eq i.succ
  change f.vertexEquiv (if i ∈ S then 1 else 0) = (if i ∈ T then 1 else 0) at h
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

private theorem capSingleCutData_normal_form {k : ℕ}
    (D : MulticurveCutData (k+1) 1) (hD : D.ConnectedWithin univ)
    (hN : D.components = 2) (hG : ∀ c, D.genus c = 0) :
    ∃ S : Finset (Fin k), Nonempty (D.Isomorphism (capSingleCutData S)) := by
  let e₀ : Fin D.components ≃ Fin 2 := finCongr hN
  let e := e₀.trans (Equiv.swap (e₀ (D.cuspVertex 0)) 0)
  have h0 : e (D.cuspVertex 0) = 0 := Equiv.swap_apply_left _ _
  let S := univ.filter (fun i : Fin k => e (D.cuspVertex i.succ) = 1)
  let endpoints : Fin 2 → Fin 2 := fun s => e (D.edgeVertex (0,s))
  have he : Function.Surjective endpoints := by
    intro q
    obtain ⟨p,hp⟩ := (CutGraphData.edgeVertex_surjective D (by decide : 1 ≤ 1) hD) (e.symm q)
    have hfst : p = (0,p.2) := Prod.ext (Subsingleton.elim _ _) rfl
    refine ⟨p.2,?_⟩
    change e (D.edgeVertex (0,p.2)) = q
    rw [← hfst,hp,e.apply_symm_apply]
  have hne : endpoints 1 ≠ endpoints 0 := by
    intro h
    have hconst (j : Fin 2) : endpoints j = endpoints 0 := by
      fin_cases j <;> first | rfl | exact h
    obtain ⟨i,hi⟩ := he 0
    obtain ⟨j,hj⟩ := he 1
    have h01 := hi.symm.trans ((hconst i).trans ((hconst j).symm.trans hj))
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have hFlip : ∀ j : Fin 2,
      endpoints j = if endpoints 0 ≠ 0 then j.rev else j := by
    intro j
    by_cases h : endpoints 0 = 0
    · have he1 := Fin.eq_one_of_ne_zero (endpoints 1) (h ▸ hne)
      fin_cases j <;> simp [h,he1]
    · have he0 := Fin.eq_one_of_ne_zero (endpoints 0) h
      have he1 : endpoints 1 = 0 := by
        by_contra hn
        exact hne ((Fin.eq_one_of_ne_zero _ hn).trans he0.symm)
      fin_cases j <;> simp [he0,he1]
  refine ⟨S,⟨{
    vertexEquiv := e
    flip := fun _ => decide (endpoints 0 ≠ 0)
    genus_eq := fun c => (hG c).symm
    cusp_eq := ?_
    edge_eq := ?_ }⟩⟩
  · intro i
    refine Fin.cases h0 (fun j => ?_) i
    change e (D.cuspVertex j.succ) = if j ∈ S then 1 else 0
    simp only [S,mem_filter,mem_univ,true_and]
    split_ifs with h
    · exact h
    · apply Fin.ext
      have hlt := (e (D.cuspVertex j.succ)).isLt
      have hn : (e (D.cuspVertex j.succ)).val ≠ 1 := fun hz => h (Fin.ext hz)
      omega
  · intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change endpoints j = (if decide (endpoints 0 ≠ 0) then j.rev else j)
    by_cases h : endpoints 0 = 0 <;> simpa [h] using hFlip j


section OrbitCensus

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {T : TightRegions G} {H : HyperbolicCurveGeometry.{u,v,w} G}
  {Q : TightGeodesicGeometry G T H}
  (A : TightMulticurveTopology.{u,v,w,z} G T H Q)

abbrev CapSeparatingOrbit (k : ℕ) :=
  {o : A.Orbit 0 (k+1) 1 // 2 ≤ (A.cut o).components}

private theorem capOrbit_exists_leafLabels {k : ℕ} (o : CapSeparatingOrbit A k) :
    ∃ S : Finset (Fin k), Nonempty ((A.cut o.val).Isomorphism (capSingleCutData S)) := by
  have hN := CutGraph.components_le (A.cut o.val) (A.cut_connected o.val)
  have hcomp : (A.cut o.val).components = 2 := by
    have := o.property
    omega
  have hG : ∀ c, (A.cut o.val).genus c = 0 := by
    intro c
    have hEuler := A.cut_euler o.val
    have hzero : ∑ v, (A.cut o.val).genus v = 0 := by omega
    have hle := Finset.single_le_sum (f := (A.cut o.val).genus)
      (fun i (_ : i ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ c)
    omega
  exact capSingleCutData_normal_form (A.cut o.val) (A.cut_connected o.val) hcomp hG

/-- The literal cusp labels on the opposite side of the outer cuff. -/
def cutLeafLabels {k : ℕ} (o : CapSeparatingOrbit A k) :
    Finset (Fin k) := (capOrbit_exists_leafLabels A o).choose

/-- Reading off the actual cusp labels preserves the root cuff and all cut
incidences. Orbit uniqueness is the existing marked cut classifier. -/
theorem capOrbit_cut_isomorphic {k : ℕ} (o : CapSeparatingOrbit A k) :
    Nonempty ((A.cut o.val).Isomorphism (capSingleCutData (cutLeafLabels A o))) := by
  exact (capOrbit_exists_leafLabels A o).choose_spec

private theorem capLeafBounds {k : ℕ} (o : CapSeparatingOrbit A k) :
    2 ≤ (cutLeafLabels A o).card ∧ (cutLeafLabels A o).card < k := by
  let f := (capOrbit_cut_isomorphic A o).some
  let S := cutLeafLabels A o
  have hStable (v : Fin 2) : Stable 0 ((capSingleCutData S).boundaryCount v) := by
    have h := A.cut_stable o.val (f.vertexEquiv.symm v)
    rw [f.boundaryCount_eq, f.vertexEquiv.apply_symm_apply] at h
    have hg := f.genus_eq (f.vertexEquiv.symm v)
    change 0 = (A.cut o.val).genus (f.vertexEquiv.symm v) at hg
    rw [← hg] at h
    exact h
  have hr := hStable 0
  have hl := hStable 1
  rw [(capSingleCutData_boundaries S).1] at hr
  rw [(capSingleCutData_boundaries S).2] at hl
  unfold Stable at hr hl
  change 2 ≤ S.card ∧ S.card < k
  omega

/-- On the original protected orbit type, fixing the outer cuff removes the
side-exchange ambiguity. The leaf labels biject to all eligible subsets. -/
def capSeparatingOrbitEquiv (k : ℕ) : CapSeparatingOrbit A k ≃
    {S : Finset (Fin k) // 2 ≤ S.card ∧ S.card < k} := by
  let read : CapSeparatingOrbit A k → {S : Finset (Fin k) // 2 ≤ S.card ∧ S.card < k} :=
    fun o => ⟨cutLeafLabels A o,capLeafBounds A o⟩
  apply Equiv.ofBijective read
  constructor
  · intro o q h
    apply Subtype.ext
    have hEq := congrArg Subtype.val h
    change cutLeafLabels A o = cutLeafLabels A q at hEq
    apply A.cut_classifies
    let f := (capOrbit_cut_isomorphic A o).some
    let g := (capOrbit_cut_isomorphic A q).some
    have g' : (A.cut q.val).Isomorphism (capSingleCutData (cutLeafLabels A o)) := hEq ▸ g
    exact ⟨f.trans g'.symm⟩
  · rintro ⟨S,hl,hr⟩
    have hStable : ∀ c : Fin 2, Stable 0 ((capSingleCutData S).boundaryCount c) := by
      intro c
      fin_cases c
      · change Stable 0 ((capSingleCutData S).boundaryCount 0)
        rw [(capSingleCutData_boundaries S).1]
        unfold Stable
        omega
      · change Stable 0 ((capSingleCutData S).boundaryCount 1)
        rw [(capSingleCutData_boundaries S).2]
        unfold Stable
        omega
    obtain ⟨o,⟨f⟩⟩ := A.cut_realizes (g := 0) (by unfold Stable; omega)
      (capSingleCutData S) hStable (capSingleCutData_connected S) (by simp)
    have hN := Fintype.card_congr f.vertexEquiv
    have ho : 2 ≤ (A.cut o).components := by simpa using hN.le
    refine ⟨⟨o,ho⟩,Subtype.ext ?_⟩
    let q := (capOrbit_cut_isomorphic A ⟨o,ho⟩).some
    exact capSingleCutData_isomorphic_subset_eq (q.symm.trans f.symm)

/-- Each allocation with l leaf cusps contributes exactly one orbit. The
root cuff distinguishes the sides even when they have the same size. -/
theorem capSeparatingOrbit_card_leaf {k l : ℕ} (hl : 2 ≤ l) (hk : l < k) :
    Fintype.card {o : CapSeparatingOrbit A k // (cutLeafLabels A o).card = l} =
      k.choose l := by
  let e := capSeparatingOrbitEquiv A k
  let S := (Finset.univ : Finset (Fin k)).powersetCard l
  let E : {o : CapSeparatingOrbit A k // (cutLeafLabels A o).card = l} ≃ S :=
    { toFun := fun o => ⟨(e o.val).val,mem_powersetCard.mpr ⟨subset_univ _,o.property⟩⟩
      invFun := fun i => ⟨e.symm ⟨i.val,by
        have hi := (mem_powersetCard.mp i.property).2
        simpa [hi] using And.intro hl hk⟩,by
          change (e (e.symm _)).val.card = l
          rw [e.apply_symm_apply]
          exact (mem_powersetCard.mp i.property).2⟩
      left_inv := fun o => Subtype.ext (e.symm_apply_apply o.val)
      right_inv := by
        intro i
        apply Subtype.ext
        change (e (e.symm _)).val = i.val
        rw [e.apply_symm_apply] }
  rw [Fintype.card_congr E,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

end OrbitCensus

end WP.V5.Stage1.PruningAttachment
