import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Region

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common Set

theorem spinePath_prefix (w : Spine 0) {n h : ℕ} (hn : n ≤ h) :
    (spinePath w n).IsPrefix (spinePath w h) := by
  induction hn with
  | refl => exact List.prefix_refl _
  | @step h hh ih => exact ih.trans (by rw [spinePath_succ];exact List.prefix_append _ _)

theorem below_mono (c : Code) {a b : List Bool} (hab : a.IsPrefix b) (v : Vertex c) :
    Below c b v → Below c a v := by
  rintro ⟨p,hp,hb⟩
  exact ⟨p,hp,hab.trans hb⟩

def outsideEmbed (w : Spine 0) (c : Code) {n h : ℕ} (hn : n ≤ h) :
    OutsideVertices c (spinePath w n) → OutsideVertices c (spinePath w h) :=
  fun v => ⟨v.val,fun hh => v.property (below_mono c (spinePath_prefix w hn) v.val hh)⟩

def graftRegionEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (n : ℕ) (hn : n ≤ h) :
    OutsideVertices (.inl t) (spinePath w n) ≃ OutsideVertices (.inr w) (spinePath w n) where
  toFun v :=
    ⟨(graftOutsideEquiv w t h T ht (outsideEmbed w (.inl t) hn v)).val,
      by rintro ⟨p,hp,hpre⟩;exact v.property ⟨p,hp,hpre⟩⟩
  invFun v :=
    ⟨((graftOutsideEquiv w t h T ht).symm (outsideEmbed w (.inr w) hn v)).val,
      by rintro ⟨p,hp,hpre⟩;exact v.property ⟨p,hp,hpre⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem eqvGen_invariant {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (hP : ∀ x y, r x y → (P x ↔ P y)) {x y : α} (hxy : Relation.EqvGen r x y) : P x ↔ P y := by
  induction hxy with
  | rel x y hh => exact hP x y hh
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem eqvGen_restrict {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (hP : ∀ x y, r x y → (P x ↔ P y)) {x y : α}
    (hxy : Relation.EqvGen r x y) (hx : P x) (hy : P y) :
    Relation.EqvGen (fun a b : {v // P v} => r a.val b.val) ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction hxy with
  | rel x y hh => exact .rel _ _ hh
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ (ih hy hx)
  | trans x y z h₁ _ ih₁ ih₂ =>
    have hm : P y := (eqvGen_invariant r P hP h₁).mp hx
    exact .trans _ _ _ (ih₁ hx hm) (ih₂ hm hy)

theorem eqvGen_map {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (f : α → β)
    (hf : ∀ x y, r x y → s (f x) (f y)) {x y : α} (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction hxy with
  | rel x y hh => exact .rel _ _ (hf x y hh)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Whole-component transport from the original global quotient, not just
connectivity in an artificially restricted graph. The two actual cut
hypotheses are supplied below by the proved literal prefix dictionary. -/
theorem region_blob_iff (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T)
    (i : ℕ) (hi : i+1 ≤ h)
    (uf vf : Vertex (.inl t)) (hu : uf.val = some (spinePath w i))
    (hv : vf.val = some (spinePath w (i+1)))
    (hcf : CutPair (.inl t) uf (continuationPort (w.val i)) vf 0)
    (hci : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x y : OutsideVertices (.inl t) (spinePath w (i+1))) :
    blobProjection (.inl t) x.val = blobProjection (.inl t) y.val ↔
      blobProjection (.inr w) (graftRegionEquiv w t h T ht (i+1) hi x).val =
        blobProjection (.inr w) (graftRegionEquiv w t h T ht (i+1) hi y).val := by
  have hb : continuationPort (w.val i) = (if !(w.val i).1 then 2 else 1) := by
    cases ho : (w.val i).1 <;> simp [continuationPort,ho]
  have hfP : ∀ a b, NoncutNeighbours (.inl t) a b →
      (¬ Below (.inl t) (spinePath w (i+1)) a ↔ ¬ Below (.inl t) (spinePath w (i+1)) b) := by
    intro a b hab
    rw [spinePath_succ]
    exact not_congr (noncut_below_iff (.inl t) _ _ uf vf hu
      (by rw [hv,spinePath_succ]) (hb ▸ hcf) a b hab)
  have hiP : ∀ a b, NoncutNeighbours (.inr w) a b →
      (¬ Below (.inr w) (spinePath w (i+1)) a ↔ ¬ Below (.inr w) (spinePath w (i+1)) b) := by
    intro a b hab
    rw [spinePath_succ]
    exact not_congr (noncut_below_iff (.inr w) _ _ (spineVertex w i) (spineVertex w (i+1)) rfl
      (by rw [spineVertex_address,spinePath_succ]) (hb ▸ hci) a b hab)
  constructor
  · intro hh
    have hr := eqvGen_restrict _ _ hfP ((blobProjection_eq_iff _ _ _).mp hh) x.property y.property
    apply (blobProjection_eq_iff _ _ _).mpr
    apply eqvGen_map _ _ (fun v => (graftRegionEquiv w t h T ht (i+1) hi v).val) ?_ hr
    intro a b hab
    exact (graftOutsideEquiv_noncut w t h T ht
      (outsideEmbed w (.inl t) hi a) (outsideEmbed w (.inl t) hi b)).mp hab
  · intro hh
    have hr := eqvGen_restrict _ _ hiP ((blobProjection_eq_iff _ _ _).mp hh)
      (graftRegionEquiv w t h T ht (i+1) hi x).property
      (graftRegionEquiv w t h T ht (i+1) hi y).property
    have hx := eqvGen_map _ (NoncutNeighbours (.inl t))
      (fun v => ((graftRegionEquiv w t h T ht (i+1) hi).symm v).val) ?_ hr
    · exact (blobProjection_eq_iff _ _ _).mpr hx
    · intro a b hab
      have hc := graftOutsideEquiv_noncut w t h T ht
        (outsideEmbed w (.inl t) hi ((graftRegionEquiv w t h T ht (i+1) hi).symm a))
        (outsideEmbed w (.inl t) hi ((graftRegionEquiv w t h T ht (i+1) hi).symm b))
      exact hc.mpr hab


def observedSpineVertex (w : Spine 0) (h k : ℕ) (hk : k < h) :
    OutsideVertices (.inr w) (spinePath w h) :=
  ⟨spineVertex w k,by
    rintro ⟨p,hp,hpre⟩
    have he : p = spinePath w k := Option.some.inj hp.symm
    have hl := hpre.length_le
    rw [he,spinePath_length,spinePath_length] at hl
    omega⟩

def observedFiniteSpineVertex (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k < h) :
    OutsideVertices (.inl t) (spinePath w h) :=
  (graftOutsideEquiv w t h T ht).symm (observedSpineVertex w h k hk)

theorem observedFiniteSpineVertex_address (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k < h) :
    (observedFiniteSpineVertex w t h T ht k hk).val.val = some (spinePath w k) := rfl

theorem actual_graft_cut (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0) :
    CutPair (.inl t) (observedFiniteSpineVertex w t h T ht i (by omega)).val
      (continuationPort (w.val i)) (observedFiniteSpineVertex w t h T ht (i+1) (by omega)).val 0 := by
  exact (graftOutsideEquiv_cut w t h T ht
    (observedFiniteSpineVertex w t h T ht i (by omega))
    (observedFiniteSpineVertex w t h T ht (i+1) (by omega)) _ _).mpr hc

theorem actual_region_blob_iff (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x y : OutsideVertices (.inl t) (spinePath w (i+1))) :
    blobProjection (.inl t) x.val = blobProjection (.inl t) y.val ↔
      blobProjection (.inr w) (graftRegionEquiv w t h T ht (i+1) (by omega) x).val =
        blobProjection (.inr w) (graftRegionEquiv w t h T ht (i+1) (by omega) y).val :=
  region_blob_iff w t h T ht i (by omega)
    (observedFiniteSpineVertex w t h T ht i (by omega)).val
    (observedFiniteSpineVertex w t h T ht (i+1) (by omega)).val rfl rfl
    (actual_graft_cut w t h T ht i hi hc) hc x y

theorem actual_finite_blob_outside (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (v : Vertex (.inl t)) (hv : blobProjection (.inl t) v = blobProjection (.inl t) x.val) :
    ¬ Below (.inl t) (spinePath w (i+1)) v := by
  have hb : continuationPort (w.val i) = (if !(w.val i).1 then 2 else 1) := by
    cases ho : (w.val i).1 <;> simp [continuationPort,ho]
  have he := same_blob_below_iff (.inl t) (spinePath w i) (!(w.val i).1)
    (observedFiniteSpineVertex w t h T ht i (by omega)).val
    (observedFiniteSpineVertex w t h T ht (i+1) (by omega)).val rfl
    (by rw [observedFiniteSpineVertex_address,spinePath_succ])
    (hb ▸ actual_graft_cut w t h T ht i hi hc) v x.val hv
  rw [spinePath_succ]
  exact fun hh => x.property (by simpa only [spinePath_succ] using he.mp hh)

theorem actual_infinite_blob_outside (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inr w) (spinePath w (i+1)))
    (v : Vertex (.inr w)) (hv : blobProjection (.inr w) v = blobProjection (.inr w) x.val) :
    ¬ Below (.inr w) (spinePath w (i+1)) v := by
  have hb : continuationPort (w.val i) = (if !(w.val i).1 then 2 else 1) := by
    cases ho : (w.val i).1 <;> simp [continuationPort,ho]
  have he := same_blob_below_iff (.inr w) (spinePath w i) (!(w.val i).1)
    (spineVertex w i) (spineVertex w (i+1)) rfl
    (by rw [spineVertex_address,spinePath_succ]) (hb ▸ hc) v x.val hv
  rw [spinePath_succ]
  exact fun hh => x.property (by simpa only [spinePath_succ] using he.mp hh)

theorem actual_observed_blob_membership (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (v : OutsideVertices (.inl t) (spinePath w h)) :
    blobProjection (.inl t) v.val = blobProjection (.inl t) x.val ↔
      blobProjection (.inr w) (graftOutsideEquiv w t h T ht v).val =
        blobProjection (.inr w) (graftRegionEquiv w t h T ht (i+1) (by omega) x).val := by
  by_cases hv : Below (.inl t) (spinePath w (i+1)) v.val
  · constructor
    · intro he
      exact False.elim (actual_finite_blob_outside w t h T ht i hi hc x v.val he hv)
    · intro he
      have hn := actual_infinite_blob_outside w i hc
        (graftRegionEquiv w t h T ht (i+1) (by omega) x)
        (graftOutsideEquiv w t h T ht v).val he
      exact False.elim (hn hv)
  · exact actual_region_blob_iff w t h T ht i hi hc ⟨v.val,hv⟩ x

end WP.V5.Brownian.BC.HeadBlob
