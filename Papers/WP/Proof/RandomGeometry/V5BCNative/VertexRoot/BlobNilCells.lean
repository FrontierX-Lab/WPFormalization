import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchCells

/-! Exact trivial red-blob cells. Both the black incoming-root chart and the
red incoming-root chart are genuine unit-volume cells. The no-red nil patch
is empty. This checks the first nontrivial tilde-root multiplicity literally. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

theorem adjacentSides_ne (c : Code) (v w : Vertex c) (j k : Fin 3)
    (h : AdjacentSides c v j w k) : v ≠ w := by
  intro hw
  subst w
  obtain ⟨_,p,hp, hroot | hchild⟩ := h
  · rw [hroot.2.1] at hp
    cases hp
  · obtain ⟨q,b,hpword,hq,_⟩ := hchild
    have he : p = q := Option.some.inj (hp.symm.trans hq)
    have hlen := congrArg List.length hpword
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [he] at hlen
    omega

theorem paired_ne (c : Code) (v w : Vertex c) (j k : Fin 3)
    (h : Paired c v j w k) : v ≠ w := by
  rcases h with h | h
  · exact adjacentSides_ne c v w j k h
  · exact (adjacentSides_ne c w v k j h).symm

theorem nil_angles_none (x : Coordinates .nil) (v : VertexIndex .nil) :
    vertexAngles (.inl ⟨.nil,x⟩) (vertexIndexEquiv ⟨.nil,x⟩ v) = none := by
  rcases v with v | v <;> cases v <;> rfl

theorem trivial_red_blob_cell (r : LeafIndex .nil) (x : Coordinates .nil) :
    BlobPatchCell ⟨.nil,some r⟩ x := by
  let p : PatchShape := ⟨.nil,some r⟩
  have hcount : associatedCount p = 1 := by rw [associatedCount_eq]; rfl
  have hsub : Subsingleton (InteriorIndex p) := by
    change Subsingleton (Empty ⊕ Unit)
    infer_instance
  have hsame : ∀ v w : VertexIndex .nil, IsInterior p v → IsInterior p w → v = w := by
    intro v w hv hw
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb⟩ := hw
    exact ha.symm.trans ((congrArg (interiorEmbedding p) (hsub.elim a b)).trans hb)
  refine ⟨patchIncomingType_bounds p, by rw [hcount]; omega, ?_⟩
  intro v w j k hpair
  have hv : NonobtuseHalf (.inl ⟨.nil,x⟩) (vertexIndexEquiv ⟨.nil,x⟩ v) j := by
    rw [NonobtuseHalf, nil_angles_none]
    trivial
  have hw : NonobtuseHalf (.inl ⟨.nil,x⟩) (vertexIndexEquiv ⟨.nil,x⟩ w) k := by
    rw [NonobtuseHalf, nil_angles_none]
    trivial
  refine ⟨?_, fun _ => ⟨hpair,hv,hw⟩, fun _ => ⟨hpair,hv,hw⟩⟩
  intro hinside
  have he := hsame v w hinside.1 hinside.2
  exact False.elim (paired_ne _ _ _ _ _ hpair (congrArg (vertexIndexEquiv ⟨.nil,x⟩) he))

theorem trivial_red_blob_cellMeasure (r : LeafIndex .nil) :
    patchCellMeasure ⟨.nil,some r⟩ = angleVolume .nil := by
  rw [patchCellMeasure, show {x | BlobPatchCell ⟨.nil,some r⟩ x} = univ by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact trivial_red_blob_cell r x,
    Measure.restrict_univ]

theorem trivial_red_blob_volume (r : LeafIndex .nil) :
    patchAngularVolume ⟨.nil,some r⟩ = 1 := by
  rw [patchAngularVolume, trivial_red_blob_cellMeasure]
  change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
  rw [Measure.pi_univ]
  simp

end WP.V5.Brownian.BC.VertexRoot
