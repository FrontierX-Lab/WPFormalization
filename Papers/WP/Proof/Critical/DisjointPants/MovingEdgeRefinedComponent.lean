import Papers.WP.Proof.Critical.DisjointPants.MovingEdgePreservedPants
import Papers.WP.Proof.Critical.MovingEdgeBoundaryCost
import Papers.WP.Proof.Critical.CutGraphData
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport
import Papers.WP.Proof.RandomGeometry.PantsMomentIntegration

/-! Restrict an actual augmented cut to one coarse component. Its marked
ends are the genuine coarse boundaries, while its cutting edges are precisely
the forgotten edges in that component. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Critical.DisjointPants.RefinedComponent

open Set Finset WP.External
open scoped BigOperators Classical

variable {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
  {ι : Fin q ↪ Fin r} (R : D.Gluing ι E) (c : Fin E.components)

abbrev Vertex := {a : Fin D.components // R.vertexMap a=c}
abbrev Edge := {e : Fin r // e∉range ι ∧ R.vertexMap (D.edgeVertex (e,0))=c}

private def oldSide (a : Fin q × Fin 2) : Fin r × Fin 2 :=
  (ι a.1,if R.flip a.1 then a.2.rev else a.2)

private theorem oldSide_injective : Function.Injective (oldSide R) := by
  rintro ⟨e,b⟩ ⟨f,d⟩ h
  have he : e=f := ι.injective (congrArg Prod.fst h)
  subst f
  have hf := congrArg Prod.snd h
  change (if R.flip e then b.rev else b)=(if R.flip e then d.rev else d) at hf
  cases hh : R.flip e
  · have hb : b=d := by simpa only [hh,Bool.false_eq_true,ite_false] using hf
    rw [hb]
  · have hb : b.rev=d.rev := by simpa only [hh,ite_true] using hf
    have he := congrArg Fin.rev hb
    simp only [Fin.rev_rev] at he
    rw [he]

private theorem oldSide_vertex (p : Fin q × Fin 2) :
    R.vertexMap (D.edgeVertex (oldSide R p)) = E.edgeVertex p :=
  (R.edge_eq p.1 p.2).symm

private theorem deletedSide_vertex (e : Edge R c) (b : Fin 2) :
    R.vertexMap (D.edgeVertex (e.val,b))=c := by
  fin_cases b
  · exact e.property.2
  · exact (R.deleted_same_vertex e.val e.property.1).symm.trans e.property.2

private def labelVertex (D : MulticurveCutData n r) : (Fin n ⊕ (Fin r × Fin 2)) → Fin D.components :=
  Sum.elim D.cuspVertex D.edgeVertex

private def labelMap : E.Boundary c ⊕ (Edge R c × Fin 2) → Fin n ⊕ (Fin r × Fin 2)
  | .inl (.inl i) => .inl i.val
  | .inl (.inr e) => .inr (oldSide R e.val)
  | .inr (e,b) => .inr (e.val,b)

private theorem labelMap_vertex (b : E.Boundary c ⊕ (Edge R c × Fin 2)) :
    R.vertexMap (labelVertex D (labelMap R c b))=c := by
  rcases b with (i|a) | ⟨e,k⟩
  · exact (R.cusp_eq _).symm.trans i.property
  · exact (oldSide_vertex R _).trans a.property
  · exact deletedSide_vertex R c e k

private theorem labelMap_injective : Function.Injective (labelMap R c) := by
  intro a b h
  rcases a with (i|e) | ⟨j,k⟩ <;> rcases b with (i'|e') | ⟨j',k'⟩
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Sum.inl.inj h))
  · simp [labelMap] at h
  · simp [labelMap] at h
  · simp [labelMap] at h
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (oldSide_injective R (Sum.inr.inj h)))
  · have he : ι e.val.1 = j'.val := congrArg Prod.fst (Sum.inr.inj h)
    exact False.elim (j'.property.1 ⟨e.val.1,he⟩)
  · simp [labelMap] at h
  · have he : j.val = ι e'.val.1 := congrArg Prod.fst (Sum.inr.inj h)
    exact False.elim (j.property.1 ⟨e'.val.1,he.symm⟩)
  · have he : (j.val,k)=(j'.val,k') := Sum.inr.inj h
    have hj : j=j' := Subtype.ext (congrArg (fun p : Fin r × Fin 2 => p.1) he)
    have hk : k=k' := congrArg (fun p : Fin r × Fin 2 => p.2) he
    rw [hj,hk]

private theorem labelMap_surjective_on_fibre (b : Fin n ⊕ (Fin r × Fin 2))
    (hb : R.vertexMap (labelVertex D b)=c) : ∃ a, labelMap R c a=b := by
  rcases b with i | ⟨e,b⟩
  · exact ⟨.inl (.inl ⟨i,(R.cusp_eq i).trans hb⟩),rfl⟩
  · by_cases he : e ∈ range ι
    · obtain ⟨f,rfl⟩ := he
      let k := if R.flip f then b.rev else b
      have hside : oldSide R (f,k) = (ι f,b) := by
        cases hh : R.flip f <;> simp [oldSide,k,hh]
      have hCoarse : E.edgeVertex (f,k)=c := by
        rw [←oldSide_vertex R (f,k),hside]
        exact hb
      exact ⟨.inl (.inr ⟨(f,k),hCoarse⟩),congrArg Sum.inr hside⟩
    · have hb0 : R.vertexMap (D.edgeVertex (e,0))=c := by
        fin_cases b
        · exact hb
        · exact (R.deleted_same_vertex e he).trans hb
      exact ⟨.inr (⟨e,he,hb0⟩,b),rfl⟩

private def vertexIndex := (Fintype.equivFin (Vertex R c)).symm

private def edgeIndex := (Fintype.equivFin (Edge R c)).symm

private def endIndex := (Fintype.equivFin (E.Boundary c)).symm

/-- The literal cut descriptor over this coarse component after forgetting
all other fine components and identifying old boundary labels. -/
def descriptor : MulticurveCutData (E.boundaryCount c) (Fintype.card (Edge R c)) where
  components := Fintype.card (Vertex R c)
  genus a := D.genus ((vertexIndex R c a).val)
  cuspVertex i := (vertexIndex R c).symm
    ⟨labelVertex D (labelMap R c (.inl (endIndex c i))),
      labelMap_vertex R c (.inl (endIndex c i))⟩
  edgeVertex p := (vertexIndex R c).symm
    ⟨D.edgeVertex ((edgeIndex R c p.1).val,p.2),deletedSide_vertex R c (edgeIndex R c p.1) p.2⟩

/-- The old physical length vector is precisely the original coarse
boundary vector. New physical lengths are pulled back from the corresponding
marked forgotten edges. -/
def newLength (x : Fin r → ℝ) : Fin (Fintype.card (Edge R c)) → ℝ :=
  fun j => x (edgeIndex R c j).val

/-- Read the actual fine component occupying this labelled descriptor vertex. -/
def fineVertex (a : Fin (descriptor R c).components) : Fin D.components :=
  (vertexIndex R c a).val

private def descriptorLabel (b : Fin (E.boundaryCount c) ⊕
    (Fin (Fintype.card (Edge R c)) × Fin 2)) : Fin n ⊕ (Fin r × Fin 2) :=
  labelMap R c ((Equiv.sumCongr (endIndex c)
    (Equiv.prodCongr (edgeIndex R c) (Equiv.refl (Fin 2)))) b)

private theorem descriptorLabel_vertex
    (b : Fin (E.boundaryCount c) ⊕ (Fin (Fintype.card (Edge R c)) × Fin 2)) :
    labelVertex D (descriptorLabel R c b) = fineVertex R c (labelVertex (descriptor R c) b) := by
  rcases b with i | ⟨j,b⟩ <;>
    simp only [labelVertex,Sum.elim_inl,Sum.elim_inr,fineVertex,descriptor,Equiv.apply_symm_apply] <;> rfl

private def boundaryLabelsEquiv {N k : ℕ} (Q : MulticurveCutData N k) (a : Fin Q.components) :
    Q.Boundary a ≃ {b // labelVertex Q b=a} := by
  let f (b : Q.Boundary a) : {b // labelVertex Q b=a} :=
    ⟨Q.totalBoundaryEquiv ⟨a,b⟩,by cases b with
      | inl i => exact i.property
      | inr e => exact e.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b d h
    exact eq_of_heq (Sigma.mk.inj (Q.totalBoundaryEquiv.injective (congrArg Subtype.val h))).2
  · rintro ⟨i|e,h⟩
    · exact ⟨.inl ⟨i,h⟩,Subtype.ext rfl⟩
    · exact ⟨.inr ⟨e,h⟩,Subtype.ext rfl⟩

private def fibreLabelEquiv (a : Fin (descriptor R c).components) :
    {b // labelVertex (descriptor R c) b=a} ≃ {b // labelVertex D b = fineVertex R c a} := by
  let f (b : {b // labelVertex (descriptor R c) b=a}) : {b // labelVertex D b = fineVertex R c a} :=
    ⟨descriptorLabel R c b.val,by rw [descriptorLabel_vertex,b.property]⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b d h
    apply Subtype.ext
    exact (Equiv.sumCongr (endIndex c)
      (Equiv.prodCongr (edgeIndex R c) (Equiv.refl (Fin 2)))).injective
      (labelMap_injective R c (congrArg Subtype.val h))
  · intro b
    have hb : R.vertexMap (labelVertex D b.val)=c := by
      rw [b.property]
      exact (vertexIndex R c a).property
    obtain ⟨p,hp⟩ := labelMap_surjective_on_fibre R c b.val hb
    let j := (Equiv.sumCongr (endIndex c) (Equiv.prodCongr (edgeIndex R c)
      (Equiv.refl (Fin 2)))).symm p
    have hj : descriptorLabel R c j=b.val := by
      dsimp only [descriptorLabel,j]
      rwa [Equiv.apply_symm_apply]
    have ha : labelVertex (descriptor R c) j=a := by
      apply (vertexIndex R c).injective
      apply Subtype.ext
      have h' := descriptorLabel_vertex R c j
      rw [hj,b.property] at h'
      exact h'.symm
    exact ⟨⟨j,ha⟩,Subtype.ext hj⟩

/-- Each original fine boundary is represented on the same fine piece
by the corresponding old end or by the same physical new half-side. -/
def boundaryEquiv (a : Fin (descriptor R c).components) :
    (descriptor R c).Boundary a ≃ D.Boundary (fineVertex R c a) :=
  (boundaryLabelsEquiv (descriptor R c) a).trans ((fibreLabelEquiv R c a).trans
    (boundaryLabelsEquiv D (fineVertex R c a)).symm)

private theorem boundaryEquiv_label (a : Fin (descriptor R c).components)
    (b : (descriptor R c).Boundary a) :
    D.totalBoundaryEquiv ⟨fineVertex R c a,boundaryEquiv R c a b⟩ =
      descriptorLabel R c ((descriptor R c).totalBoundaryEquiv ⟨a,b⟩) := by
  have he : boundaryLabelsEquiv D (fineVertex R c a) (boundaryEquiv R c a b) =
      fibreLabelEquiv R c a (boundaryLabelsEquiv (descriptor R c) a b) :=
    Equiv.apply_symm_apply _ _
  exact congrArg Subtype.val he

/-- The two boundary enumerations identify the same actual finite slots. -/
def boundaryIndex (a : Fin (descriptor R c).components) :
    Fin ((descriptor R c).boundaryCount a) ≃ Fin (D.boundaryCount (fineVertex R c a)) :=
  (Fintype.equivFin _).symm.trans ((boundaryEquiv R c a).trans (Fintype.equivFin _))

/-- Refinement keeps the incidence of an actual new half-side, including
the two separate incidences of a loop. Its degree is counted among only
the edges removed by the original marked gluing. -/
def forgottenHalfSideEquiv (a : Fin (descriptor R c).components) :
    {s : Fin (Fintype.card (Edge R c)) × Fin 2 // (descriptor R c).edgeVertex s = a} ≃
      {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = fineVertex R c a} := by
  let f (s : {s : Fin (Fintype.card (Edge R c)) × Fin 2 // (descriptor R c).edgeVertex s = a}) :
      {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = fineVertex R c a} :=
    ⟨((edgeIndex R c s.val.1).val,s.val.2),(edgeIndex R c s.val.1).property.1,by
      have h := congrArg (fineVertex R c) s.property
      simpa only [fineVertex,descriptor,Equiv.apply_symm_apply] using h⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro s t h
    have hval := congrArg Subtype.val h
    have hFirst := congrArg Prod.fst hval
    have hSecond := congrArg Prod.snd hval
    apply Subtype.ext
    exact Prod.ext ((edgeIndex R c).injective (Subtype.ext hFirst)) hSecond
  · rintro ⟨⟨e,b⟩,he,hb⟩
    have hV : R.vertexMap (D.edgeVertex (e,b)) = c := by
      rw [hb]
      exact (vertexIndex R c a).property
    have hV0 : R.vertexMap (D.edgeVertex (e,0)) = c := by
      fin_cases b
      · exact hV
      · exact (R.deleted_same_vertex e he).trans hV
    let j : Edge R c := ⟨e,he,hV0⟩
    let k := (edgeIndex R c).symm j
    have hk : edgeIndex R c k = j := (edgeIndex R c).apply_symm_apply j
    have ha : (descriptor R c).edgeVertex (k,b) = a := by
      apply (vertexIndex R c).injective
      apply Subtype.ext
      simp only [descriptor,Equiv.apply_symm_apply]
      change D.edgeVertex ((edgeIndex R c k).val,b) = fineVertex R c a
      rwa [hk]
    refine ⟨⟨(k,b),ha⟩,Subtype.ext ?_⟩
    change ((edgeIndex R c k).val,b) = (e,b)
    rw [hk]

/-- The original old physical half-side is the corresponding marked end of
the complement descriptor. The recorded gluing flip is applied to this
same side, including the case of a repeated primitive length. -/
theorem descriptor_retained_half_side_is_marked_end_iff
    (a : Fin (descriptor R c).components)
    (s : {p : Fin q × Fin 2 // E.edgeVertex p = c}) :
    (descriptor R c).cuspVertex ((Fintype.equivFin (E.Boundary c)) (Sum.inr s)) = a ↔
      D.edgeVertex (ι s.val.1, if R.flip s.val.1 then s.val.2.rev else s.val.2) = fineVertex R c a := by
  let p : E.Boundary c := Sum.inr s
  have hE : endIndex c (Fintype.equivFin (E.Boundary c) p) = p :=
    (Fintype.equivFin (E.Boundary c)).symm_apply_apply p
  let k := (Fintype.equivFin (E.Boundary c)) p
  have hRead : fineVertex R c ((descriptor R c).cuspVertex k) =
      D.edgeVertex (ι s.val.1, if R.flip s.val.1 then s.val.2.rev else s.val.2) := by
    change ((vertexIndex R c) ((vertexIndex R c).symm
      ⟨labelVertex D (labelMap R c (.inl (endIndex c k))),_⟩)).val = _
    simp only [Equiv.apply_symm_apply]
    change labelVertex D (labelMap R c (.inl (endIndex c (Fintype.equivFin _ p)))) = _
    rw [hE]
    rfl
  change (descriptor R c).cuspVertex k = a ↔ _
  rw [← hRead]
  constructor
  · exact congrArg (fineVertex R c)
  · intro h
    exact (vertexIndex R c).injective (Subtype.ext h)

/-- A genuine three-boundary planar piece with two new incidences
has precisely the degree-two factor in the marked complement graph.
The two incidences are counted even when both belong to one loop edge. -/
theorem descriptor_planar_degree_two_of_two_forgotten_sides
    (v : Fin D.components) (hv : R.vertexMap v = c)
    (hGenus : D.genus v = 0) (hBoundary : D.boundaryCount v = 3)
    (hTwo : Fintype.card {s : Fin r × Fin 2 // s.1 ∉ range ι ∧ D.edgeVertex s = v} = 2) :
    ∃ a : Fin (descriptor R c).components, fineVertex R c a = v ∧ (descriptor R c).genus a = 0 ∧
      WP.Critical.CutGraphData.degree (descriptor R c) a = 2 ∧
      WP.Critical.CutGraphData.cuspCount (descriptor R c) a = 1 := by
  let a := (vertexIndex R c).symm ⟨v,hv⟩
  have he : fineVertex R c a = v := congrArg Subtype.val ((vertexIndex R c).apply_symm_apply _)
  have hd : WP.Critical.CutGraphData.degree (descriptor R c) a = 2 := by
    change Fintype.card {s : Fin (Fintype.card (Edge R c)) × Fin 2 //
      (descriptor R c).edgeVertex s = a} = 2
    rw [Fintype.card_congr (forgottenHalfSideEquiv R c a)]
    simpa only [he] using hTwo
  have hb := Fintype.card_congr (boundaryEquiv R c a)
  change (descriptor R c).boundaryCount a = D.boundaryCount (fineVertex R c a) at hb
  rw [he,hBoundary,WP.Critical.CutGraphData.boundaryCount_eq,hd] at hb
  have hg : (descriptor R c).genus a = 0 := by
    change D.genus (fineVertex R c a) = 0
    rwa [he]
  exact ⟨a,he,hg,hd,by omega⟩

private def readLength (x : Fin r → ℝ) : (Fin n ⊕ (Fin r × Fin 2)) → ℝ :=
  Sum.elim (fun _ => 0) (fun e => x e.1)

private theorem descriptorLabel_length (x : Fin r → ℝ)
    (p : Fin (E.boundaryCount c) ⊕ (Fin (Fintype.card (Edge R c)) × Fin 2)) :
    readLength x (descriptorLabel R c p) =
      Sum.elim (E.boundaryLengths (x ∘ ι) c) (fun e => newLength R c x e.1) p := by
  rcases p with i | ⟨e,b⟩
  · change readLength x (labelMap R c (.inl (endIndex c i))) = E.boundaryLengths (x ∘ ι) c i
    unfold MulticurveCutData.boundaryLengths
    change _ = match endIndex c i with | .inl _ => 0 | .inr e => x (ι e.val.1)
    cases endIndex c i <;> rfl
  · rfl

open WP.V5.Stage1.MovingEdgeBoundaryCost

/-- The old-boundary lengths in (K.10) are exactly the retained physical
lengths, and each new length lies at its original fine half-side. -/
theorem marked_lengths_eq_fine_lengths (a : Fin (descriptor R c).components) (x : Fin r → ℝ) :
    markedLengths (descriptor R c) (E.boundaryLengths (x ∘ ι) c) (newLength R c x) a =
      D.boundaryLengths x (fineVertex R c a) ∘ boundaryIndex R c a := by
  funext i
  let Q := descriptor R c
  let b : Q.Boundary a := (Fintype.equivFin (Q.Boundary a)).symm i
  have h := congrArg (readLength x) (boundaryEquiv_label R c a b)
  rw [descriptorLabel_length R c] at h
  have hlo : markedLengths Q (E.boundaryLengths (x ∘ ι) c) (newLength R c x) a i =
      Sum.elim (E.boundaryLengths (x ∘ ι) c) (fun e => newLength R c x e.1)
        (Q.totalBoundaryEquiv ⟨a,b⟩) := by
    unfold markedLengths
    dsimp only [b]
    cases (Fintype.equivFin (Q.Boundary a)).symm i <;> rfl
  have hhi : (D.boundaryLengths x (fineVertex R c a) ∘ boundaryIndex R c a) i =
      readLength x (D.totalBoundaryEquiv ⟨fineVertex R c a,boundaryEquiv R c a b⟩) := by
    let d := fineVertex R c a
    let f : D.Boundary d ≃ Fin (D.boundaryCount d) := Fintype.equivFin _
    let b' := boundaryEquiv R c a b
    have hf : f.symm (boundaryIndex R c a i) = b' := f.symm_apply_apply b'
    calc
      _ = readLength x (D.totalBoundaryEquiv ⟨d,f.symm (boundaryIndex R c a i)⟩) := by
        change D.boundaryLengths x d (boundaryIndex R c a i) = _
        unfold MulticurveCutData.boundaryLengths
        change (match f.symm (boundaryIndex R c a i) with
          | .inl _ => 0
          | .inr e => x e.val.1) = _
        cases f.symm (boundaryIndex R c a i) <;> rfl
      _ = _ := congrArg (fun v => readLength x (D.totalBoundaryEquiv ⟨d,v⟩)) hf
  exact hlo.trans (h.symm.trans hhi.symm)

/-- The real child descriptor has the genus of its actual fine pieces and
their stable original boundary counts. -/
theorem descriptor_stable (hD : ∀ j, WP.Stable (D.genus j) (D.boundaryCount j))
    (a : Fin (descriptor R c).components) :
    WP.Stable ((descriptor R c).genus a) ((descriptor R c).boundaryCount a) := by
  have h := Fintype.card_congr (boundaryEquiv R c a)
  change (descriptor R c).boundaryCount a = D.boundaryCount (fineVertex R c a) at h
  rw [h]
  exact hD (fineVertex R c a)

/-- The refined graph is connected because the forgotten physical curves
connect precisely the fine pieces in this actual coarse component. -/
theorem descriptor_connected : (descriptor R c).ConnectedWithin univ := by
  let J := vertexIndex R c
  have hStep {u v : Fin D.components} (hr : D.DeletedAdjacent ι u v)
      (hu : R.vertexMap u=c) : R.vertexMap v=c := by
    obtain ⟨j,hj,h | h⟩ := hr
    · exact ((congrArg R.vertexMap h.2).symm.trans (R.deleted_same_vertex j hj).symm).trans
        ((congrArg R.vertexMap h.1).trans hu)
    · exact ((congrArg R.vertexMap h.2).symm.trans (R.deleted_same_vertex j hj)).trans
        ((congrArg R.vertexMap h.1).trans hu)
  have hAdj {u v : Fin D.components} (hr : D.DeletedAdjacent ι u v)
      (hu : R.vertexMap u=c) (hv : R.vertexMap v=c) :
      (descriptor R c).AdjacentWithin univ (J.symm ⟨u,hu⟩) (J.symm ⟨v,hv⟩) := by
    obtain ⟨j,hj,h⟩ := hr
    have h₀ : R.vertexMap (D.edgeVertex (j,0))=c := h.elim
      (fun hh => (congrArg R.vertexMap hh.1).trans hu) (fun hh => (congrArg R.vertexMap hh.2).trans hv)
    let e : Edge R c := ⟨j,hj,h₀⟩
    let k := (edgeIndex R c).symm e
    have hk : edgeIndex R c k=e := (edgeIndex R c).apply_symm_apply e
    have hSide (t : Fin 2) : ((descriptor R c).edgeVertex (k,t)) =
        J.symm ⟨D.edgeVertex (j,t),by rw [← show (e.val : Fin r)=j from rfl]; exact deletedSide_vertex R c e t⟩ := by
      apply J.injective
      apply Subtype.ext
      simp only [Equiv.apply_symm_apply,descriptor,show J=vertexIndex R c from rfl,hk]
      rfl
    have hMap (w : Fin D.components) (hw : R.vertexMap w=c) (t : Fin 2)
        (hTw : D.edgeVertex (j,t)=w) : (descriptor R c).edgeVertex (k,t) = J.symm ⟨w,hw⟩ :=
      (hSide t).trans (congrArg J.symm (Subtype.ext hTw))
    exact ⟨mem_univ _,mem_univ _,k,h.elim
      (fun he => Or.inl ⟨hMap u hu 0 he.1,hMap v hv 1 he.2⟩)
      (fun he => Or.inr ⟨hMap u hu 1 he.1,hMap v hv 0 he.2⟩)⟩
  have hLift {u v : Fin D.components} (p : Relation.ReflTransGen (D.DeletedAdjacent ι) u v)
      (hu : R.vertexMap u=c) (hv : R.vertexMap v=c) :
      Relation.ReflTransGen ((descriptor R c).AdjacentWithin univ) (J.symm ⟨u,hu⟩) (J.symm ⟨v,hv⟩) := by
    induction p with
    | refl => exact .refl
    | @tail v w _ he ih =>
      have hv' : R.vertexMap v=c := by
        apply hStep (u:=w)
        · obtain ⟨j,hj,h | h⟩ := he
          · exact ⟨j,hj,Or.inr ⟨h.2,h.1⟩⟩
          · exact ⟨j,hj,Or.inl ⟨h.2,h.1⟩⟩
        · exact hv
      exact (ih hv').tail (hAdj he hv' hv)
  obtain ⟨u,hu⟩ := R.vertex_surjective c
  refine ⟨⟨J.symm ⟨u,hu⟩,mem_univ _⟩,fun a _ b _ => ?_⟩
  have h₀ : R.vertexMap (J a).val=c := (J a).property
  have h₁ : R.vertexMap (J b).val=c := (J b).property
  simpa only [Subtype.eta,Equiv.symm_apply_apply] using
    hLift (R.fiber_connected (J a).val (J b).val (h₀.trans h₁.symm)) h₀ h₁

/-- The original orientable genus identity on the genuine child descriptor
in the old component, with the literal number of new cuts. -/
theorem descriptor_genus_euler :
    (∑ a, (descriptor R c).genus a)+Fintype.card (Edge R c)+1 =
      E.genus c+(descriptor R c).components := by
  let U := Finset.univ.filter (fun a : Fin D.components => R.vertexMap a=c)
  let J := Finset.univ.filter (fun j : Fin r => j∉range ι ∧ R.vertexMap (D.edgeVertex (j,0))=c)
  have hU : (descriptor R c).components = U.card := by
    change Fintype.card (Vertex R c) = U.card
    exact Fintype.card_subtype _
  have hJ : Fintype.card (Edge R c) = J.card := by
    unfold Edge
    rw [Fintype.card_subtype]
  have hSum : (∑ a, (descriptor R c).genus a) = ∑ a ∈ U,D.genus a := by
    calc
      _ = ∑ a : Vertex R c,D.genus a.val :=
        Fintype.sum_equiv (vertexIndex R c) _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype (p := fun a => R.vertexMap a=c) U
        (by intro a; simp [U]) D.genus).symm
  calc
    _ = (∑ a ∈ U,D.genus a)+J.card+1 := congrArg (·+1) (congrArg₂ (·+·) hSum hJ)
    _ = E.genus c+U.card := (R.genus_euler c).symm
    _ = _ := congrArg (E.genus c + ·) hU.symm

/-- The normalized physical volume on one refined piece is exactly the
original WP volume on that same fine piece. The old and new lengths of
(K.10) are supplied by the exact boundary dictionary. -/
theorem marked_piece_wpVolume_eq {P : WP.PsiTheory} (G : WeilPeterssonGeometry P)
    (hD : ∀ j, WP.Stable (D.genus j) (D.boundaryCount j))
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) (a : Fin (descriptor R c).components) :
    wpVolume G ((descriptor R c).genus a) ((descriptor R c).boundaryCount a)
      (markedLengths (descriptor R c) (E.boundaryLengths (x ∘ ι) c) (newLength R c x) a) =
      wpVolume G (D.genus (fineVertex R c a)) (D.boundaryCount (fineVertex R c a))
        (D.boundaryLengths x (fineVertex R c a)) := by
  rw [marked_lengths_eq_fine_lengths]
  have hL : ∀ i, 0 ≤ D.boundaryLengths x (fineVertex R c a) i :=
    D.boundaryLengths_nonneg x hx (fineVertex R c a)
  have hPos (i : Fin ((descriptor R c).boundaryCount a)) :
      0 ≤ (D.boundaryLengths x (fineVertex R c a) ∘ boundaryIndex R c a) i :=
    hL (boundaryIndex R c a i)
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (descriptor_stable R c hD a) hPos,
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hD _) hL]
  exact WP.boundaryVolumeModel_reindex P _ _ _ _ (boundaryIndex R c a)

private def vertexAssembly :
    (Σ c : Fin E.components,Fin (descriptor R c).components) ≃ Fin D.components :=
  (Equiv.sigmaCongrRight (vertexIndex R)).trans (Equiv.sigmaFiberEquiv R.vertexMap)

/-- The actual refined WP integrand factors into the old components with
their original boundary vectors. Each new physical edge occurs in the
single coarse component where its two ends were reglued. -/
theorem augmented_volumeProduct_eq_refinements {P : WP.PsiTheory} (G : WeilPeterssonGeometry P)
    (hD : ∀ j, WP.Stable (D.genus j) (D.boundaryCount j))
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    D.volumeProduct G x =
      ∏ c : Fin E.components, ∏ a : Fin (descriptor R c).components,
        wpVolume G ((descriptor R c).genus a) ((descriptor R c).boundaryCount a)
          (markedLengths (descriptor R c) (E.boundaryLengths (x ∘ ι) c) (newLength R c x) a) := by
  simp only [marked_piece_wpVolume_eq R _ G hD x hx]
  let f (b : Σ c : Fin E.components, Fin (descriptor R c).components) :=
    wpVolume G (D.genus (fineVertex R b.1 b.2)) (D.boundaryCount (fineVertex R b.1 b.2))
      (D.boundaryLengths x (fineVertex R b.1 b.2))
  change D.volumeProduct G x = ∏ c : Fin E.components, ∏ a, f ⟨c,a⟩
  rw [←Fintype.prod_sigma f]
  symm
  exact Fintype.prod_equiv (vertexAssembly R) f _ (fun _ => rfl)

open WP WP.RandomGeometry

private theorem pants_leaf_actual_volume {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {N k : ℕ} {Q : MulticurveCutData N k} {j : Fin k} {a : Fin Q.components}
    (hP : PantsLeafData Q j a) (x : Fin k → ℝ) (hx : ∀ e, 0 ≤ x e) :
    wpVolume G (Q.genus a) (Q.boundaryCount a) (Q.boundaryLengths x a) = 1 := by
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _
    (by rw [hP.genus_zero,pantsLeaf_boundaryCount Q _ _ hP]; norm_num [Stable])
    (Q.boundaryLengths_nonneg x hx a)]
  rw [hP.genus_zero]
  have h (m : ℕ) (hm : m=3) (s : Fin m → ℝ) : boundaryVolumeModel P 0 m s=1 := by
    subst m
    exact pants_boundary_volume_genus_zero_three P s
  exact h _ (pantsLeaf_boundaryCount Q _ _ hP) _

/-- In the actual augmented integral all original marked pants have factor
one. The only surviving quotient is precisely the original complementary
component cut along its new physical curves, with its retained boundary vector. -/
theorem augmented_volume_ratio_eq_refined_complement {P : PsiTheory} (G : WeilPeterssonGeometry P)
    (c₀ : Fin E.components) (hLeaf : ∀ c, c≠c₀ → ∃ e,PantsLeafData E e c)
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a))
    (x : Fin r → ℝ) (hx : ∀ e,0 ≤ x e) :
    D.volumeProduct G x / E.volumeProduct G (x ∘ ι) =
      (∏ a : Fin (descriptor R c₀).components,
        wpVolume G ((descriptor R c₀).genus a) ((descriptor R c₀).boundaryCount a)
          (markedLengths (descriptor R c₀) (E.boundaryLengths (x ∘ ι) c₀) (newLength R c₀ x) a)) /
        wpVolume G (E.genus c₀) (E.boundaryCount c₀) (E.boundaryLengths (x ∘ ι) c₀) := by
  rw [augmented_volumeProduct_eq_refinements R G hD x hx]
  congr 1
  · apply Finset.prod_eq_single c₀
    · intro c _ hc
      obtain ⟨e,hP⟩ := hLeaf c hc
      obtain ⟨b,hb,hPb,_⟩ := moving_witness_pants_leaf_unchanged R hD e c hP
      apply Finset.prod_eq_one
      intro a _
      have hEq : fineVertex R c a=b := (hb _).mp (vertexIndex R c a).property
      rw [marked_piece_wpVolume_eq R c G hD x hx a,hEq]
      exact pants_leaf_actual_volume G hPb x hx
    · simp
  · unfold MulticurveCutData.volumeProduct
    apply Finset.prod_eq_single c₀
    · intro c _ hc
      obtain ⟨e,hP⟩ := hLeaf c hc
      exact pants_leaf_actual_volume G hP (x ∘ ι) (fun j => hx (ι j))
    · simp

/-- The exact (K.10) exponential charge applies to the same augmented
Campbell integrand, after discarding the preserved unit pants factors. -/
theorem augmented_volume_ratio_le_refined_complement {P : PsiTheory} (G : WeilPeterssonGeometry P)
    (c₀ : Fin E.components) (hLeaf : ∀ c, c≠c₀ → ∃ e,PantsLeafData E e c)
    (hc₀ : Stable (E.genus c₀) (E.boundaryCount c₀))
    (hD : ∀ a, Stable (D.genus a) (D.boundaryCount a))
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    D.volumeProduct G x / E.volumeProduct G (x ∘ ι) ≤
      Real.exp ((∑ j, E.boundaryLengths (x ∘ ι) c₀ j)/2 + (∑ e, newLength R c₀ x e)) *
      ((∏ a : Fin (descriptor R c₀).components,
        cuspVolume G ((descriptor R c₀).genus a) ((descriptor R c₀).boundaryCount a)) /
        cuspVolume G (E.genus c₀) (E.boundaryCount c₀)) := by
  rw [augmented_volume_ratio_eq_refined_complement R G c₀ hLeaf hD x hx]
  exact moving_edge_marked_volume_cost (descriptor R c₀) G _ hc₀
    (descriptor_stable R c₀ hD) _ (E.boundaryLengths_nonneg (x ∘ ι) (fun j => hx (ι j)) c₀)
    _ (fun e => hx (edgeIndex R c₀ e).val)

/-- For the original marked Campbell star, the actual augmented volume
ratio has the published old-length and new-length charge, with denominator
at genus `g` and exactly `n-q` unglued ends. -/
theorem actual_pants_star_augmented_volume_cost {P : PsiTheory} {G : WeilPeterssonGeometry P}
    {H : HyperbolicCurveGeometry G} {T : MulticurveTopology G H} {g n r q : ℕ}
    (E₀ : PantsStarOrbit T g n q) (D₀ : T.Orbit g n r) {ι : Fin q ↪ Fin r}
    (R : (T.cut D₀).Gluing ι (T.cut E₀.val)) (hn : 2*q ≤ n)
    (x : Fin r → ℝ) (hx : ∀ e,0 ≤ x e) (S B : ℝ)
    (hS : ∀ j,x (ι j) ≤ S) (hB : (∑ e ∈ univ.filter (· ∉ range ι),x e) ≤ B) :
    let c₀ := (pantsOrbitLabelIso T E₀).vertexEquiv (0 : Fin (q+1))
    let Q := descriptor R c₀
    (T.cut D₀).volumeProduct G x / (T.cut E₀.val).volumeProduct G (x ∘ ι) ≤
      Real.exp (q*S/2+B)*((∏ a, cuspVolume G (Q.genus a) (Q.boundaryCount a))/cuspVolume G g (n-q)) := by
  let f := pantsOrbitLabel T E₀
  let I := pantsOrbitLabelIso T E₀
  let c₀ := I.vertexEquiv (0 : Fin (q+1))
  let Q := descriptor R c₀
  let E := T.cut E₀.val
  let D := T.cut D₀
  change D.volumeProduct G x / E.volumeProduct G (x ∘ ι) ≤ _
  have hLeaf (c : Fin E.components) (hc : c≠c₀) : ∃ j,PantsLeafData E j c := by
    let b := I.vertexEquiv.symm c
    have hb : I.vertexEquiv b=c := I.vertexEquiv.apply_symm_apply c
    obtain ⟨j,hj⟩ : ∃ j : Fin q,j.succ=b := by
      refine ⟨b.pred ?_,Fin.succ_pred _ _⟩
      exact fun he => hc (hb.symm.trans (congrArg I.vertexEquiv he))
    have he : I.vertexEquiv j.succ=c := (congrArg I.vertexEquiv hj).trans hb
    have hP := pantsStar_leafData g n q f j
    have hs : I.vertices {j.succ} = {c} := by simp [MulticurveCutData.Isomorphism.vertices,he]
    refine ⟨j,⟨?_,?_,?_,?_⟩⟩
    · rw [←he,I.genus_eq]
      exact hP.genus_zero
    · rw [←hs,I.cuspSet_vertices]
      exact hP.two_cusps
    · rw [←hs,I.internalEdges_vertices]
      exact hP.no_internal
    · rw [←hs,I.crossingEdges_vertices]
      exact hP.crossing
  have hGg : E.genus c₀ = g := (I.genus_eq _).trans (by simp [pantsCutGraph])
  let e₀ := pantsStarRootLengthIndexEquiv g n q f hn
  let e₁ := I.boundaryIndexEquiv (0 : Fin (q+1))
  have hc₀ : E.boundaryCount c₀ = n-q := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (e₀.trans e₁)).symm
  have hL : (E.boundaryLengths (x ∘ ι) c₀ ∘ (e₀.trans e₁)) =
      activeBoundaryLengths (show q≤n-q by omega) (x ∘ ι) := by
    rw [show (E.boundaryLengths (x ∘ ι) c₀ ∘ (e₀.trans e₁)) =
      (E.boundaryLengths (x ∘ ι) c₀ ∘ e₁) ∘ e₀ from rfl,
      show E.boundaryLengths (x ∘ ι) c₀ ∘ e₁ = _ from I.boundaryLengths_reindex (x ∘ ι) _,
      pantsStar_root_lengths g n q f hn]
  have hOld : (∑ j, E.boundaryLengths (x ∘ ι) c₀ j) ≤ q*S := by
    calc
      _ = ∑ j, activeBoundaryLengths (show q≤n-q by omega) (x ∘ ι) j :=
        (Fintype.sum_equiv (e₀.trans e₁) _ _ (fun j => (congrFun hL j).symm)).symm
      _ = ∑ j, x (ι j) := activeBoundaryLengths_sum (show q≤n-q by omega) (x ∘ ι)
      _ ≤ ∑ _ : Fin q,S := Finset.sum_le_sum (fun j _ => hS j)
      _ = _ := by simp
  have hNew : (∑ e,newLength R c₀ x e) ≤ B := by
    calc
      _ = ∑ e : Edge R c₀,x e.val := Fintype.sum_equiv (edgeIndex R c₀) _ _ (fun _ => rfl)
      _ = ∑ e ∈ univ.filter (fun e => e∉range ι ∧ R.vertexMap (D.edgeVertex (e,0))=c₀),x e :=
        (Finset.sum_subtype _ (by
          intro e
          exact ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨mem_univ _,he⟩⟩) x).symm
      _ ≤ ∑ e ∈ univ.filter (· ∉ range ι),x e :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩) (fun e _ _ => hx e)
      _ ≤ B := hB
  have h := augmented_volume_ratio_le_refined_complement R G c₀ hLeaf
    (T.cut_stable E₀.val c₀) (T.cut_stable D₀) x hx
  rw [show cuspVolume G (E.genus c₀) (E.boundaryCount c₀) = cuspVolume G g (n-q) from
    congrArg₂ (cuspVolume G) hGg hc₀] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · linarith only [hOld,hNew]
  · exact div_nonneg (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

end WP.V5.Critical.DisjointPants.RefinedComponent
