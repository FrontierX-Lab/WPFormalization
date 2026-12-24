import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.Window

/-! Every actual finite payload at a WHOLE original root-component boundary
is retained. Root vertices and outside stubs are not confused. -/
noncomputable section
namespace WP.V5.Brownian.BC.BoundaryPayload
open Common FirstCut HeadBlob VertexRoot
open WP.V5.Brownian.BC.Geometry

theorem actual_graft_finite_payload (w : Spine 0) (F : FiniteTree) (h : ℕ)
    (T : AngleTree) (hF : decode F.1 F.2=graftPrefix h (takePrefix h w.val) T)
    (p : List Bool) (hp : ¬ (spinePath w h).IsPrefix p) (t : AngleTree) (L : ℝ)
    (ht : trace (.inr w) p=some (.finite t,L)) :
    trace (.inl F) p=some (.finite t,L) := by
  have hs : stepWindow w 0 h=takePrefix h w.val := by
    funext j
    simp only [stepWindow,takePrefix,Nat.zero_add]
  have he := finite_payload_graft_window w (.inl F) 0 h T 0 p
    (by simpa only [directionWindow_zero_start] using hp) t L ht
  rw [hs] at he
  simpa only [traceFrom,trace,initialState,hF] using he

/-- The genuine original root component cannot cross the actual cut edge.
Thus every neighbor stub of any of its vertices is fully observed by i+2. -/
theorem root_boundary_stub_observed (w : Spine 0) (i h : ℕ) (hi : i+2≤h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (u b : Vertex (.inr w)) (j k : Fin 3)
    (hu : blobProjection (.inr w) u=blobProjection (.inr w) (rootVertex _))
    (he : Paired (.inr w) u j b k) : ¬Below (.inr w) (spinePath w h) b := by
  have hr : ¬Below (.inr w) (spinePath w (i+1)) (rootVertex _) := by
    rintro ⟨p,hp,_⟩
    cases hp
  have hou := actual_infinite_blob_outside w i hc ⟨rootVertex _,hr⟩ u hu
  exact paired_neighbor_observed w (.inr w) i h hi
    (spineVertex w i) (spineVertex w (i+1)) rfl rfl u b j k hou he

/-- Whole decorated finite tree AND original lambda label at every actual
root boundary, for all real terminal trees. No conditional-law field occurs. -/
theorem whole_root_finite_boundary_payload (w : Spine 0) (F : FiniteTree) (h : ℕ)
    (T : AngleTree) (hF : decode F.1 F.2=graftPrefix h (takePrefix h w.val) T)
    (i : ℕ) (hi : i+2≤h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (u b : Vertex (.inr w)) (j k : Fin 3)
    (hu : blobProjection (.inr w) u=blobProjection (.inr w) (rootVertex _))
    (he : Paired (.inr w) u j b k)
    (p : List Bool) (hb : b.val=some p) (t : AngleTree) (L : ℝ)
    (ht : trace (.inr w) p=some (.finite t,L)) :
    trace (.inl F) p=some (.finite t,L) := by
  have ho := root_boundary_stub_observed w i h hi hc u b j k hu he
  apply actual_graft_finite_payload w F h T hF p ?_ t L ht
  exact fun hp => ho ⟨p,hb,hp⟩

end WP.V5.Brownian.BC.BoundaryPayload
