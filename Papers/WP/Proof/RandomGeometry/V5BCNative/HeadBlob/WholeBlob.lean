import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Stability

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common Common.Followup Set

/-- The identity of actual stored addresses gives an equivalence of WHOLE
global quotient components. No vertex, red leaf or terminal is inserted. -/
def wholeBlobEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1))) :
    BlobVertices (.inl t) (blobProjection (.inl t) x.val) ≃
      BlobVertices (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) where
  toFun v :=
    let z : OutsideVertices (.inl t) (spinePath w (i+1)) :=
      ⟨v.val,actual_finite_blob_outside w t h T ht i hi hc x v.val v.property⟩
    ⟨(graftRegionEquiv w t h T ht (i+1) (by omega) z).val,
      (actual_region_blob_iff w t h T ht i hi hc z x).mp v.property⟩
  invFun v :=
    let z : OutsideVertices (.inr w) (spinePath w (i+1)) :=
      ⟨v.val,actual_infinite_blob_outside w i hc
        (graftRegionEquiv w t h T ht (i+1) (by omega) x) v.val v.property⟩
    let z' := (graftRegionEquiv w t h T ht (i+1) (by omega)).symm z
    ⟨z'.val,(actual_region_blob_iff w t h T ht i hi hc z' x).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wholeBlobEquiv_address (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (v : BlobVertices (.inl t) (blobProjection (.inl t) x.val)) :
    (wholeBlobEquiv w t h T ht i hi hc x v).val.val = v.val.val := rfl

theorem wholeBlobEquiv_data (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (v : BlobVertices (.inl t) (blobProjection (.inl t) x.val)) :
    vertexAngles (.inl t) v.val = vertexAngles (.inr w) (wholeBlobEquiv w t h T ht i hi hc x v).val ∧
    incomingLabel (.inl t) v.val = incomingLabel (.inr w) (wholeBlobEquiv w t h T ht i hi hc x v).val :=
  graftOutsideEquiv_data w t h T ht
    (outsideEmbed w (.inl t) (by omega : i+1 ≤ h)
      ⟨v.val,actual_finite_blob_outside w t h T ht i hi hc x v.val v.property⟩)

theorem paired_neighbor_observed (w : Spine 0) (c : Code) (i h : ℕ) (hi : i+2 ≤ h)
    (u v : Vertex c) (hu : u.val = some (spinePath w i))
    (hv : v.val = some (spinePath w (i+1)))
    (a b : Vertex c) (j k : Fin 3) (ha : ¬ Below c (spinePath w (i+1)) a)
    (hp : Paired c a j b k) : ¬ Below c (spinePath w h) b := by
  by_cases hb : Below c (spinePath w (i+1)) b
  · have hh := paired_crossing c (spinePath w i) (!(w.val i).1) u v hu
      (by rw [hv,spinePath_succ]) a b j k hp
      (by simpa only [spinePath_succ] using ha) (by simpa only [spinePath_succ] using hb)
    rcases hh with ⟨_,rfl,_,_⟩
    rintro ⟨p,hp,hpre⟩
    have he : p = spinePath w (i+1) := Option.some.inj (hp.symm.trans hv)
    have hl := hpre.length_le
    rw [he,spinePath_length,spinePath_length] at hl
    omega
  · exact fun hh => hb (below_mono c (spinePath_prefix w (by omega : i+1 ≤ h)) b hh)

/-- Every boundary-port witness is also in the observed region. In
particular, the distinguished continuing child is retained as the SAME
cut-edge stub, rather than replaced by an artificial leaf. -/
theorem finite_blob_neighbor_observed (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (a : BlobVertices (.inl t) (blobProjection (.inl t) x.val))
    (b : Vertex (.inl t)) (j k : Fin 3) (hp : Paired (.inl t) a.val j b k) :
    ¬ Below (.inl t) (spinePath w h) b :=
  paired_neighbor_observed w (.inl t) i h hi
    (observedFiniteSpineVertex w t h T ht i (by omega)).val
    (observedFiniteSpineVertex w t h T ht (i+1) (by omega)).val rfl rfl a.val b j k
    (actual_finite_blob_outside w t h T ht i hi hc x a.val a.property) hp

def wholePortEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1))) :
    BoundaryPort (.inl t) (blobProjection (.inl t) x.val) ≃
      BoundaryPort (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) where
  toFun q := by
    let a : BlobVertices (.inl t) (blobProjection (.inl t) x.val) := ⟨q.val.1,q.property.1⟩
    let av : OutsideVertices (.inl t) (spinePath w h) :=
      outsideEmbed w (.inl t) (by omega : i+1 ≤ h)
        ⟨a.val,actual_finite_blob_outside w t h T ht i hi hc x a.val a.property⟩
    refine ⟨((wholeBlobEquiv w t h T ht i hi hc x a).val,q.val.2),
      (wholeBlobEquiv w t h T ht i hi hc x a).property,?_⟩
    obtain ⟨b,k,hb,hne⟩ := q.property.2
    let bv : OutsideVertices (.inl t) (spinePath w h) :=
      ⟨b,finite_blob_neighbor_observed w t h T ht i hi hc x a b q.val.2 k hb.1⟩
    refine ⟨(graftOutsideEquiv w t h T ht bv).val,k,
      (graftOutsideEquiv_cut w t h T ht av bv q.val.2 k).mp hb,?_⟩
    exact fun he => hne ((actual_observed_blob_membership w t h T ht i hi hc x bv).mpr he)
  invFun q := by
    let xi := graftRegionEquiv w t h T ht (i+1) (by omega) x
    let a : BlobVertices (.inr w) (blobProjection (.inr w) xi.val) := ⟨q.val.1,q.property.1⟩
    let af := (wholeBlobEquiv w t h T ht i hi hc x).symm a
    let av : OutsideVertices (.inl t) (spinePath w h) :=
      outsideEmbed w (.inl t) (by omega : i+1 ≤ h)
        ⟨af.val,actual_finite_blob_outside w t h T ht i hi hc x af.val af.property⟩
    refine ⟨(af.val,q.val.2),af.property,?_⟩
    obtain ⟨b,k,hb,hne⟩ := q.property.2
    have ha := actual_infinite_blob_outside w i hc xi a.val a.property
    have hn := paired_neighbor_observed w (.inr w) i h hi (spineVertex w i)
      (spineVertex w (i+1)) rfl rfl a.val b q.val.2 k ha hb.1
    let bi : OutsideVertices (.inr w) (spinePath w h) := ⟨b,hn⟩
    let bf := (graftOutsideEquiv w t h T ht).symm bi
    refine ⟨bf.val,k,(graftOutsideEquiv_cut w t h T ht av bf q.val.2 k).mpr hb,?_⟩
    exact fun he => hne ((actual_observed_blob_membership w t h T ht i hi hc x bf).mp he)
  left_inv _ := rfl
  right_inv _ := rfl

theorem wholePortEquiv_address_port (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (q : BoundaryPort (.inl t) (blobProjection (.inl t) x.val)) :
    (wholePortEquiv w t h T ht i hi hc x q).val.1.val = q.val.1.val ∧
    (wholePortEquiv w t h T ht i hi hc x q).val.2 = q.val.2 := ⟨rfl,rfl⟩


def wholeLeafEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1))) :
    BlobLeaves (.inl t) (blobProjection (.inl t) x.val) ≃
      BlobLeaves (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) where
  toFun v := by
    let z : BlobVertices (.inl t) (blobProjection (.inl t) x.val) := ⟨v.val,v.property.1⟩
    let u := wholeBlobEquiv w t h T ht i hi hc x z
    refine ⟨u.val,u.property,?_⟩
    change vertexAngles (.inr w) u.val = none
    rw [← (wholeBlobEquiv_data w t h T ht i hi hc x z).1]
    exact v.property.2
  invFun v := by
    let z : BlobVertices (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) := ⟨v.val,v.property.1⟩
    let u := (wholeBlobEquiv w t h T ht i hi hc x).symm z
    refine ⟨u.val,u.property,?_⟩
    change vertexAngles (.inl t) u.val = none
    rw [(wholeBlobEquiv_data w t h T ht i hi hc x u).1]
    exact v.property.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem whole_blob_counts (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1))) :
    associatedVertexCount (.inl t) (blobProjection (.inl t) x.val) =
      associatedVertexCount (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) ∧
    blackDegree (.inl t) (blobProjection (.inl t) x.val) =
      blackDegree (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) ∧
    redLeafCount (.inl t) (blobProjection (.inl t) x.val) =
      redLeafCount (.inr w) (blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val) :=
  ⟨Nat.card_congr (wholeBlobEquiv w t h T ht i hi hc x),
    Nat.card_congr (wholePortEquiv w t h T ht i hi hc x),
    Nat.card_congr (wholeLeafEquiv w t h T ht i hi hc x)⟩

/-- The outside endpoint of EVERY port is the same actual stub address,
with its actual angles and label. This also covers the surviving spine
child; that child is not replaced by a nil leaf. -/
theorem wholePortEquiv_stub (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2 = graftPrefix h (takePrefix h w.val) T) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (x : OutsideVertices (.inl t) (spinePath w (i+1)))
    (q : BoundaryPort (.inl t) (blobProjection (.inl t) x.val))
    (b : Vertex (.inl t)) (k : Fin 3) (hb : CutPair (.inl t) q.val.1 q.val.2 b k)
    (hne : blobProjection (.inl t) b ≠ blobProjection (.inl t) x.val) :
    ∃ bi : Vertex (.inr w), bi.val = b.val ∧
      vertexAngles (.inr w) bi = vertexAngles (.inl t) b ∧
      incomingLabel (.inr w) bi = incomingLabel (.inl t) b ∧
      CutPair (.inr w) (wholePortEquiv w t h T ht i hi hc x q).val.1 q.val.2 bi k ∧
      blobProjection (.inr w) bi ≠ blobProjection (.inr w)
        (graftRegionEquiv w t h T ht (i+1) (by omega) x).val := by
  let a : BlobVertices (.inl t) (blobProjection (.inl t) x.val) := ⟨q.val.1,q.property.1⟩
  let av : OutsideVertices (.inl t) (spinePath w h) := outsideEmbed w (.inl t) (by omega : i+1 ≤ h)
    ⟨a.val,actual_finite_blob_outside w t h T ht i hi hc x a.val a.property⟩
  let bv : OutsideVertices (.inl t) (spinePath w h) :=
    ⟨b,finite_blob_neighbor_observed w t h T ht i hi hc x a b q.val.2 k hb.1⟩
  have hd := graftOutsideEquiv_data w t h T ht bv
  refine ⟨(graftOutsideEquiv w t h T ht bv).val,rfl,hd.1.symm,hd.2.symm,
    (graftOutsideEquiv_cut w t h T ht av bv q.val.2 k).mp hb,?_⟩
  exact fun he => hne ((actual_observed_blob_membership w t h T ht i hi hc x bv).mpr he)

/-- Literal original marked finite trees on a matching live prefix. Native
N is the nonroot leaf count; the retained terminal has exactly N−M>0.
The conclusion is the WHOLE observed global blob and all ports, not a
new law or a conditional-independence premise. -/
theorem actual_matching_prefix_whole_blob (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (he : actualPrefixCode h q = Sum.inr (takePrefix h w.val)) (i : ℕ) (hi : i+2 ≤ h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0) :
    ∃ (T : AngleTree) (ht : decode q.1 q.2.1 = graftPrefix h (takePrefix h w.val) T),
      T.numLeaves = q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧
      0 < T.numLeaves ∧ prefixMass h (takePrefix h w.val) < q.1.numLeaves ∧
      ∀ x : OutsideVertices (.inl ⟨q.1,q.2.1⟩) (spinePath w (i+1)),
        Nonempty (BlobVertices (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BlobVertices (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) ∧
        Nonempty (BoundaryPort (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BoundaryPort (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) ∧
        Nonempty (BlobLeaves (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BlobLeaves (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) := by
  obtain ⟨T,ht,hm,hpos,hlt⟩ := actual_live_prefix_reconstruction h q _ he
  refine ⟨T,ht,hm,hpos,hlt,?_⟩
  intro x
  exact ⟨⟨wholeBlobEquiv w ⟨q.1,q.2.1⟩ h T ht i hi hc x⟩,
    ⟨wholePortEquiv w ⟨q.1,q.2.1⟩ h T ht i hi hc x⟩,
    ⟨wholeLeafEquiv w ⟨q.1,q.2.1⟩ h T ht i hi hc x⟩⟩


theorem literal_cut_at_first_value (w : Spine 0) (i : ℕ) (hi : firstLiteralSpineCut w = (i : ℕ∞)) :
    CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0 := by
  by_contra hn
  have hold := (firstLiteralSpineCut_ge_iff w i).mp hi.ge
  have hnew : (i+1 : ℕ∞) ≤ firstLiteralSpineCut w := by
    apply (firstLiteralSpineCut_ge_iff w (i+1)).mpr
    intro j hj
    by_cases hji : j < i
    · exact hold j hji
    · have he : j = i := by omega
      simpa only [he] using hn
  rw [hi] at hnew
  have hbad : i+1 ≤ i := by exact_mod_cast hnew
  omega

/-- First-cut specialization. The detector uses two steps, so the required
window is τ+2, not a one-step stopping-time/strong-Markov assertion. -/
theorem actual_first_cut_whole_blob (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (he : actualPrefixCode h q = Sum.inr (takePrefix h w.val)) (i : ℕ)
    (hfirst : firstLiteralSpineCut w = (i : ℕ∞)) (hi : i+2 ≤ h) :
    ∃ (T : AngleTree) (ht : decode q.1 q.2.1 = graftPrefix h (takePrefix h w.val) T),
      T.numLeaves = q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧
      0 < T.numLeaves ∧ prefixMass h (takePrefix h w.val) < q.1.numLeaves ∧
      ∀ x : OutsideVertices (.inl ⟨q.1,q.2.1⟩) (spinePath w (i+1)),
        Nonempty (BlobVertices (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BlobVertices (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) ∧
        Nonempty (BoundaryPort (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BoundaryPort (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) ∧
        Nonempty (BlobLeaves (.inl ⟨q.1,q.2.1⟩) (blobProjection (.inl ⟨q.1,q.2.1⟩) x.val) ≃
          BlobLeaves (.inr w) (blobProjection (.inr w)
            (graftRegionEquiv w ⟨q.1,q.2.1⟩ h T ht (i+1) (by omega) x).val)) :=
  actual_matching_prefix_whole_blob h q w he i hi (literal_cut_at_first_value w i hfirst)

end WP.V5.Brownian.BC.HeadBlob
