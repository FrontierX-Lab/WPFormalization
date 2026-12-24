import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.SpineExtent

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common Set MeasureTheory

theorem finite_blob_outside_spine_cut (w : Spine 0) (i : ℕ)
    (hcut : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
      (spineVertex w (i+1)) 0)
    (x : Vertex (.inr w)) (hx : ¬ Below (.inr w) (spinePath w (i+1)) x) :
    Set.Finite {v : Vertex (.inr w) | blobProjection (.inr w) v = blobProjection (.inr w) x} := by
  apply (finite_spine_outside_vertices w (i+1)).subset
  intro v hv
  have hp : continuationPort (w.val i) = (if !(w.val i).1 then 2 else 1) := by
    cases hb : (w.val i).1 <;> simp [continuationPort,hb]
  have hc : CutPair (.inr w) (spineVertex w i) (if !(w.val i).1 then 2 else 1)
      (spineVertex w (i+1)) 0 := hp ▸ hcut
  have he := same_blob_below_iff (.inr w) (spinePath w i) (!(w.val i).1)
    (spineVertex w i) (spineVertex w (i+1)) rfl (by rw [spineVertex_address,spinePath_succ]) hc v x hv
  exact fun hh => hx (by rw [spinePath_succ];exact he.mp (by simpa only [spinePath_succ] using hh))

theorem root_not_below (w : Spine 0) (n : ℕ) :
    ¬ Below (.inr w) (spinePath w n) (rootVertex (.inr w)) := by
  rintro ⟨p,hp,_⟩
  cases hp

theorem head_not_below (w : Spine 0) (n : ℕ) (hn : 0 < n) :
    ¬ Below (.inr w) (spinePath w n) (spineVertex w 0) := by
  rintro ⟨p,hp,hnp⟩
  have he : p = [] := Option.some.inj hp.symm
  have hl := hnp.length_le
  rw [spinePath_length,he] at hl
  simp only [List.length_nil] at hl
  omega

/-- Both the original incoming-leaf component and the first cubic component
are genuinely finite. They need not coincide: the incoming edge may be cut. -/
theorem actual_root_head_blob_finite_of_cut (w : Spine 0) (i : ℕ)
    (hcut : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
      (spineVertex w (i+1)) 0) :
    Finite (BlobVertices (.inr w) (blobProjection (.inr w) (rootVertex (.inr w)))) ∧
    Finite (BlobVertices (.inr w) (blobProjection (.inr w) (spineVertex w 0))) := by
  constructor
  · exact (finite_blob_outside_spine_cut w i hcut _ (root_not_below w (i+1))).to_subtype
  · exact (finite_blob_outside_spine_cut w i hcut _ (head_not_below w (i+1) (by omega))).to_subtype

theorem finite_blob_ports (c : Code) (b : Blob c) [Finite (BlobVertices c b)] :
    Finite (BoundaryPort c b) := by
  let f : BoundaryPort c b → BlobVertices c b × Fin 3 := fun q => (⟨q.val.1,q.property.1⟩,q.val.2)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  have h₁ : x.val.1 = y.val.1 := congrArg (fun q : BlobVertices c b × Fin 3 => q.1.val) h
  have h₂ : x.val.2 = y.val.2 := congrArg (fun q : BlobVertices c b × Fin 3 => q.2) h
  exact Prod.ext h₁ h₂

theorem finite_blob_leaves (c : Code) (b : Blob c) [Finite (BlobVertices c b)] :
    Finite (BlobLeaves c b) := by
  apply Finite.of_injective (fun q : BlobLeaves c b => (⟨q.val,q.property.1⟩ : BlobVertices c b))
  intro x y h
  exact Subtype.ext (congrArg (fun q : BlobVertices c b => q.val) h)

theorem literal_finite_cut_exists (w : Spine 0) (hf : firstLiteralSpineCut w < ⊤) :
    ∃ i : ℕ, CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
      (spineVertex w (i+1)) 0 := by
  classical
  by_contra hn
  have hall := not_exists.mp hn
  have he : firstLiteralSpineCut w = ⊤ := by
    simp [firstLiteralSpineCut,hall]
  rw [he] at hf
  exact (lt_irrefl _ hf)

theorem actual_source_ae_finite_root_head_blob (S : ClassicalSpineSource zeroSpineType) :
    ∀ᵐ w ∂S.probability,
      Finite (BlobVertices (.inr w) (blobProjection (.inr w) (rootVertex (.inr w)))) ∧
      Finite (BlobVertices (.inr w) (blobProjection (.inr w) (spineVertex w 0))) := by
  filter_upwards [actual_source_ae_finite_literal_cut S] with w hw
  obtain ⟨i,hi⟩ := literal_finite_cut_exists w hw
  exact actual_root_head_blob_finite_of_cut w i hi

end WP.V5.Brownian.BC.HeadBlob
