import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.WholeBlob
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutLiteralSupport.Reconstruction

/-! A literal finite probe of the actual infinite source after a real cut.
Whole global components/ports are reused from the proved noescape theorem;
this is not an assumption that a truncated connected set exhausts a blob. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutGlobalSupport
open Common FirstCut HeadBlob VertexRoot ComponentPruning
open WP.V5.Brownian.BC.Geometry Set

def probeTree (w : Spine 0) (i : ℕ) : AngleTree :=
  graftPrefix (i+2) (takePrefix (i+2) w.val) .nil

def probeFinite (w : Spine 0) (i : ℕ) : FiniteTree := packAngleTree (probeTree w i)

lemma probe_decode (w : Spine 0) (i : ℕ) :
    decode (probeFinite w i).1 (probeFinite w i).2=
      graftPrefix (i+2) (takePrefix (i+2) w.val) .nil := decode_pack _

def probeHead (w : Spine 0) (i : ℕ) : Vertex (.inl (probeFinite w i)) :=
  addressVertex _ [] (by trivial)

def probeAnchor (w : Spine 0) (i : ℕ) (red : Bool) : Vertex (.inl (probeFinite w i)) :=
  if red then rootVertex _ else probeHead w i

def actualAnchor (w : Spine 0) (red : Bool) : Vertex (.inr w) :=
  if red then rootVertex _ else spineVertex w 0

lemma probeAnchor_outside (w : Spine 0) (i : ℕ) (red : Bool) :
    ¬Below (.inl (probeFinite w i)) (spinePath w (i+1)) (probeAnchor w i red) := by
  cases red with
  | true => rintro ⟨p,hp,_⟩;cases hp
  | false =>
    rintro ⟨p,hp,hpre⟩
    have he : p=[] := Option.some.inj hp.symm
    have hl := hpre.length_le
    rw [he,spinePath_length,List.length_nil] at hl
    omega

def probeOutside (w : Spine 0) (i : ℕ) (red : Bool) :
    OutsideVertices (.inl (probeFinite w i)) (spinePath w (i+1)) :=
  ⟨probeAnchor w i red,probeAnchor_outside w i red⟩

/-- Both genuine original rooted components: red=true is the real incoming
root leaf, false is the adjacent cubic head. They are not assumed equal. -/
theorem probe_whole_components (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (red : Bool) :
    Nonempty (BlobVertices (.inl (probeFinite w i))
      (blobProjection _ (probeAnchor w i red)) ≃
      BlobVertices (.inr w) (blobProjection _ (actualAnchor w red))) ∧
    Nonempty (BoundaryPort (.inl (probeFinite w i))
      (blobProjection _ (probeAnchor w i red)) ≃
      BoundaryPort (.inr w) (blobProjection _ (actualAnchor w red))) ∧
    Nonempty (BlobLeaves (.inl (probeFinite w i))
      (blobProjection _ (probeAnchor w i red)) ≃
      BlobLeaves (.inr w) (blobProjection _ (actualAnchor w red))) := by
  let x := probeOutside w i red
  have hy : (graftRegionEquiv w (probeFinite w i) (i+2) .nil (probe_decode w i)
      (i+1) (by omega) x).val=actualAnchor w red := by
    apply Subtype.ext
    cases red <;> rfl
  rw [←hy]
  exact ⟨⟨wholeBlobEquiv w _ (i+2) .nil (probe_decode w i) i le_rfl hc x⟩,
    ⟨wholePortEquiv w _ (i+2) .nil (probe_decode w i) i le_rfl hc x⟩,
    ⟨wholeLeafEquiv w _ (i+2) .nil (probe_decode w i) i le_rfl hc x⟩⟩

/-- The whole-component equivalence is the SAME stored-address map and
preserves every actual angle and inherited lambda label, not just cardinality. -/
theorem probe_whole_component_data (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (red : Bool) :
    ∃ e : BlobVertices (.inl (probeFinite w i)) (blobProjection _ (probeAnchor w i red)) ≃
        BlobVertices (.inr w) (blobProjection _ (actualAnchor w red)),
      ∀ v, (e v).val.val=v.val.val ∧
        vertexAngles (.inl (probeFinite w i)) v.val=vertexAngles (.inr w) (e v).val ∧
        incomingLabel (.inl (probeFinite w i)) v.val=incomingLabel (.inr w) (e v).val := by
  let x := probeOutside w i red
  have hy : (graftRegionEquiv w (probeFinite w i) (i+2) .nil (probe_decode w i)
      (i+1) (by omega) x).val=actualAnchor w red := by
    apply Subtype.ext
    cases red <;> rfl
  rw [←hy]
  refine ⟨wholeBlobEquiv w _ (i+2) .nil (probe_decode w i) i le_rfl hc x,?_⟩
  intro v
  exact ⟨wholeBlobEquiv_address w _ (i+2) .nil (probe_decode w i) i le_rfl hc x v,
    wholeBlobEquiv_data w _ (i+2) .nil (probe_decode w i) i le_rfl hc x v⟩

/-- Every actual boundary port has the same address/side and its actual
outside stub, with original angles/label and CutPair, in the infinite Code. -/
theorem probe_whole_port_data (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (red : Bool) :
    ∃ e : BoundaryPort (.inl (probeFinite w i)) (blobProjection _ (probeAnchor w i red)) ≃
        BoundaryPort (.inr w) (blobProjection _ (actualAnchor w red)),
      (∀ q,(e q).val.1.val=q.val.1.val ∧ (e q).val.2=q.val.2) ∧
      ∀ q (b : Vertex (.inl (probeFinite w i))) (k : Fin 3),
        CutPair (.inl (probeFinite w i)) q.val.1 q.val.2 b k →
        blobProjection (.inl (probeFinite w i)) b≠blobProjection _ (probeAnchor w i red) →
        ∃ bi : Vertex (.inr w),bi.val=b.val ∧
          vertexAngles (.inr w) bi=vertexAngles (.inl (probeFinite w i)) b ∧
          incomingLabel (.inr w) bi=incomingLabel (.inl (probeFinite w i)) b ∧
          CutPair (.inr w) (e q).val.1 q.val.2 bi k ∧
          blobProjection (.inr w) bi≠blobProjection _ (actualAnchor w red) := by
  let x := probeOutside w i red
  have hy : (graftRegionEquiv w (probeFinite w i) (i+2) .nil (probe_decode w i)
      (i+1) (by omega) x).val=actualAnchor w red := by
    apply Subtype.ext
    cases red <;> rfl
  rw [←hy]
  refine ⟨wholePortEquiv w _ (i+2) .nil (probe_decode w i) i le_rfl hc x,?_,?_⟩
  · exact wholePortEquiv_address_port w _ (i+2) .nil (probe_decode w i) i le_rfl hc x
  · exact wholePortEquiv_stub w _ (i+2) .nil (probe_decode w i) i le_rfl hc x

end WP.V5.Brownian.BC.CutGlobalSupport
