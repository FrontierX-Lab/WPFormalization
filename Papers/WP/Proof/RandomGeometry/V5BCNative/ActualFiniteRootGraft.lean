import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueNormal

/-! The original finite complex as a graft with the incoming root triangle
as its sole retained patch vertex. The child retains every original
triangle except its artificial incoming vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry

/-- Graft the entire finite code onto its original incoming triangle. -/
abbrev finiteRootGraft (t : FiniteTree) : GraftedData :=
  let p : PatchShape := ⟨.nil,some (.inl ())⟩
  ⟨p,WP.V5.BC.emptyCoordinates,⟨.inr (),⟨0,interiorDegree_pos p (.inr ())⟩,triangleSide 0 0⟩,
    fun _ => .inl t⟩

private def finiteRootGraftInterior (t : FiniteTree) : InteriorIndex (finiteRootGraft t).patch :=
  .inr ()

private def finiteRootGraftPort (t : FiniteTree) : BlackPort (finiteRootGraft t).patch :=
  ⟨.inr (), fun h => by cases h⟩

private theorem finiteRootGraft_interior_eq (t : FiniteTree)
    (i : InteriorIndex (finiteRootGraft t).patch) : i = finiteRootGraftInterior t := by
  rcases i with i | i
  · exact Empty.elim i
  · cases i
    rfl

private theorem finiteRootGraft_port_eq (t : FiniteTree)
    (p : BlackPort (finiteRootGraft t).patch) : p = finiteRootGraftPort t := by
  rcases p with ⟨p,hp⟩
  cases p with
  | inl u =>
    cases u
    exact (hp rfl).elim
  | inr u =>
    cases u
    rfl

/-- The graft vertex equivalence preserves the original address of each
child triangle, and sends the original incoming root to the red patch. -/
def finiteRootGraftVertexEquiv (t : FiniteTree) :
    Vertex (.inl t) ≃ GraftVertex (finiteRootGraft t) := by
  classical
  refine
    { toFun := fun v => if h : v.val = none then .inl (finiteRootGraftInterior t)
        else .inr ⟨finiteRootGraftPort t,⟨v,h⟩⟩
      invFun := Sum.elim (fun _ => rootVertex (.inl t)) (fun p => p.2.val)
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    dsimp only
    split_ifs with h
    · exact Subtype.ext h.symm
    · rfl
  · rintro (i | ⟨p,v⟩)
    · dsimp only [Sum.elim_inl]
      rw [dite_eq_left (show (rootVertex (.inl t)).val = none from rfl)]
      exact congrArg Sum.inl (finiteRootGraft_interior_eq t i).symm
    · rcases finiteRootGraft_port_eq t p with rfl
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right v.property]

theorem finiteRootGraftVertexEquiv_root (t : FiniteTree) :
    finiteRootGraftVertexEquiv t (rootVertex (.inl t)) = Sum.inl (finiteRootGraft t).mark.1 := by
  unfold finiteRootGraftVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_left (show (rootVertex (.inl t)).val = none from rfl)]
  rfl

private theorem finiteRootGraft_patchVertex (t : FiniteTree) :
    patchVertex (finiteRootGraft t) (finiteRootGraftInterior t) =
      rootVertex (patchCode (finiteRootGraft t)) := by
  rfl

private theorem finiteRootGraft_blackStub (t : FiniteTree) :
    (blackStub (finiteRootGraft t) (finiteRootGraftPort t)).val = some [] := by
  rfl

private theorem paired_root_iff (c : Code) (v : Vertex c) (j k : Fin 3) :
    Paired c (rootVertex c) j v k ↔ v.val = some [] ∧ j = 0 ∧ k = 0 := by
  constructor
  · rintro (⟨hk,p,hp,h | h⟩ | ⟨_,p,hp,_⟩)
    · exact ⟨hp.trans (congrArg some h.1),h.2.2,hk⟩
    · obtain ⟨q,b,_,hq,_⟩ := h
      cases hq
    · cases hp
  · rintro ⟨hv,rfl,rfl⟩
    exact Or.inl ⟨rfl,[],hv,Or.inl ⟨rfl,rfl,rfl⟩⟩

private theorem finiteRootGraft_firstChild (t : FiniteTree)
    (v : RealChildVertex (.inl t)) :
    v = firstChildVertex (finiteRootGraft t) (finiteRootGraftPort t) ↔ v.val.val = some [] := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Subtype.ext (Subtype.ext h)

theorem finite_root_graft_paired (t : FiniteTree) (v w : Vertex (.inl t)) (j k : Fin 3) :
    Paired (.inl t) v j w k ↔
      graftPaired (finiteRootGraft t) (finiteRootGraftVertexEquiv t v) j
        (finiteRootGraftVertexEquiv t w) k := by
  let g := finiteRootGraft t
  let e := finiteRootGraftVertexEquiv t
  have hPatch (i a : InteriorIndex g.patch) (p : BlackPort g.patch) (j k : Fin 3) :
      (¬ Paired (patchCode g) (patchVertex g i) j (patchVertex g a) k) ∧
      (Paired (patchCode g) (patchVertex g i) j (blackStub g p) k ↔
        j = 0 ∧ k = 0) := by
    rw [finiteRootGraft_interior_eq t i, finiteRootGraft_interior_eq t a,
      finiteRootGraft_port_eq t p,
      finiteRootGraft_patchVertex, paired_root_iff, paired_root_iff, finiteRootGraft_blackStub]
    simp [rootVertex]
  cases ev : e v with
  | inl i =>
    have hv : v = rootVertex (.inl t) := by
      rw [← e.symm_apply_apply v, ev]
      rfl
    cases ew : e w with
    | inl a =>
      have hw : w = rootVertex (.inl t) := by
        rw [← e.symm_apply_apply w, ew]
        rfl
      rw [hv,hw,paired_root_iff]
      simpa [rootVertex,graftPaired] using (hPatch i a (finiteRootGraftPort t) j k).1
    | inr p =>
      obtain ⟨p,b⟩ := p
      rcases finiteRootGraft_port_eq t p with rfl
      have hw : w = b.val := by
        rw [← e.symm_apply_apply w, ew]
        rfl
      rw [hv,hw,paired_root_iff]
      constructor
      · rintro ⟨hb,rfl,rfl⟩
        refine Or.inr (Or.inr (Or.inl ⟨finiteRootGraftPort t,i,rfl,?_,rfl,?_⟩))
        · exact congrArg (fun a : RealChildVertex (.inl t) =>
            (Sum.inr ⟨finiteRootGraftPort t,a⟩ : GraftVertex g))
            ((finiteRootGraft_firstChild t b).mpr hb)
        · exact (hPatch i i (finiteRootGraftPort t) 0 0).2.mpr ⟨rfl,rfl⟩
      · rintro (⟨a,d,_,h,_⟩ | ⟨p,a,d,h,_⟩ | ⟨p,a,hi,hb,hk,hPair⟩ | ⟨p,a,h,_⟩)
        · cases h
        · cases h
        · cases hi
          rcases finiteRootGraft_port_eq t p with rfl
          have hFirst : b = firstChildVertex g (finiteRootGraftPort t) := by
            simpa using hb
          exact ⟨(finiteRootGraft_firstChild t b).mp hFirst,((hPatch i i _ j 0).2.mp hPair).1,hk⟩
        · cases h
  | inr p =>
    obtain ⟨p,a⟩ := p
    rcases finiteRootGraft_port_eq t p with rfl
    have hv : v = a.val := by
      rw [← e.symm_apply_apply v, ev]
      rfl
    cases ew : e w with
    | inl i =>
      have hw : w = rootVertex (.inl t) := by
        rw [← e.symm_apply_apply w, ew]
        rfl
      rw [hv,hw]
      constructor
      · intro h
        obtain ⟨ha,hk,hj⟩ := (paired_root_iff (.inl t) a.val k j).mp h.symm
        refine Or.inr (Or.inr (Or.inr ⟨finiteRootGraftPort t,i,rfl,?_,hj,?_⟩))
        · exact congrArg (fun b : RealChildVertex (.inl t) =>
            (Sum.inr ⟨finiteRootGraftPort t,b⟩ : GraftVertex g))
            ((finiteRootGraft_firstChild t a).mpr ha)
        · rw [finiteRootGraft_interior_eq t i, finiteRootGraft_patchVertex, paired_root_iff,
            finiteRootGraft_blackStub]
          exact ⟨rfl,hk,rfl⟩
      · rintro (⟨a,d,h,_⟩ | ⟨p,a,d,_,h,_⟩ | ⟨p,a,h,_⟩ | ⟨p,b,hi,ha,hj,hPair⟩)
        · cases h
        · cases h
        · cases h
        · cases hi
          rcases finiteRootGraft_port_eq t p with rfl
          have hFirst : a = firstChildVertex g (finiteRootGraftPort t) := by
            simpa using ha
          rw [finiteRootGraft_interior_eq t i, finiteRootGraft_patchVertex, paired_root_iff,
            finiteRootGraft_blackStub] at hPair
          exact ((paired_root_iff (.inl t) a.val k j).mpr
            ⟨(finiteRootGraft_firstChild t a).mp hFirst,hPair.2.1,hj⟩).symm
    | inr p =>
      obtain ⟨p,b⟩ := p
      rcases finiteRootGraft_port_eq t p with rfl
      have hw : w = b.val := by
        rw [← e.symm_apply_apply w, ew]
        rfl
      rw [hv,hw]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨finiteRootGraftPort t,a,b,rfl,rfl,h⟩)
      · rintro (⟨i,l,h,_⟩ | ⟨p,c,d,ha,hb,h⟩ | ⟨p,i,h,_⟩ | ⟨p,i,h,_⟩)
        · cases h
        · rcases finiteRootGraft_port_eq t p with rfl
          have hac : a = c := by simpa using ha
          have hbd : b = d := by simpa using hb
          exact hac ▸ hbd ▸ h
        · cases h
        · cases h

theorem finite_root_graft_centre (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3) :
    graftCentre (finiteRootGraft t) (finiteRootGraftVertexEquiv t v) j =
      vertexCentre (.inl t) v j := by
  unfold finiteRootGraftVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · have hv : v = rootVertex (.inl t) := Subtype.ext h
    rw [hv]
    change vertexCentre _ (patchVertex (finiteRootGraft t) (finiteRootGraftInterior t)) j = _
    rw [finiteRootGraft_patchVertex]
    rfl
  · rfl

theorem finite_root_graft_leaf (t : FiniteTree) (v : Vertex (.inl t)) :
    graftLeaf (finiteRootGraft t) (finiteRootGraftVertexEquiv t v) ↔ IsLeaf (.inl t) v := by
  unfold finiteRootGraftVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · have hv : v = rootVertex (.inl t) := Subtype.ext h
    rw [hv]
    change IsLeaf _ (patchVertex (finiteRootGraft t) (finiteRootGraftInterior t)) ↔ _
    rw [finiteRootGraft_patchVertex]
    rfl
  · rfl

theorem finite_root_graft_cut_rules (t : FiniteTree) :
    PatchCutRules (finiteRootGraft t).patch (finiteRootGraft t).angles :=
  (trivial_red_blob_cell (.inl ()) WP.V5.BC.emptyCoordinates).2.2

theorem finite_root_graft_valid_patch (t : FiniteTree) :
    ValidCode (patchCode (finiteRootGraft t)) := by
  have h := (trivial_red_blob_cell (.inl ()) WP.V5.BC.emptyCoordinates).1
  change StrictAdmissible (patchIncomingType ⟨.nil,some (.inl ())⟩) .nil
    WP.V5.BC.emptyCoordinates at h
  rw [show patchIncomingType ⟨.nil,some (.inl ())⟩ = 0 by exact ite_eq_left rfl] at h
  exact h

theorem finite_root_graft_valid_children (t : StrictFiniteTree 0) :
    ∀ p, ValidCode ((finiteRootGraft t.val).children p) :=
  fun _ => t.property

end WP.V5.Brownian.BC.FiniteForestGeometry
