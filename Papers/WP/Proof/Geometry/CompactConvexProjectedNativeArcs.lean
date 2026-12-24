import Papers.WP.Proof.Geometry.CompactConvexRestrictedStrata

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

/-- The original Klein chart restricted to the same actual K. -/
def fundamentalKleinHomeomorph : fundamentalDomain Γ C o ≃ₜ affineRegion f :=
  (klein_chart_openEmbedding.isEmbedding.homeomorphImage (fundamentalDomain Γ C o)).trans
    (Homeomorph.setCongr hmodel)

@[simp] lemma fundamentalKleinHomeomorph_coe (z : fundamentalDomain Γ C o) :
    (fundamentalKleinHomeomorph Γ C o f hmodel z).val = klein z := rfl

@[simp] lemma fundamentalKleinHomeomorph_symm_coe (z : affineRegion f) :
    klein (fundamentalKleinHomeomorph Γ C o f hmodel |>.symm z) = z.val :=
  congrArg Subtype.val ((fundamentalKleinHomeomorph Γ C o f hmodel).apply_symm_apply z)

section Vertices
variable [Finite ι]

/-- The true finite vertex set upstairs; no auxiliary intersection is called a vertex. -/
def fundamentalVertexSet : Set (fundamentalDomain Γ C o) :=
  {z | klein z ∈ (affineRegion f).extremePoints ℝ}

lemma fundamentalVertexSet_finite : (fundamentalVertexSet Γ C o f).Finite := by
  apply (finite_extremePoints_affineRegion f).preimage
  exact (klein_injective.comp Subtype.val_injective).injOn

def fundamentalVertices : Finset (fundamentalDomain Γ C o) :=
  (fundamentalVertexSet_finite Γ C o f).toFinset

@[simp] lemma mem_fundamentalVertices (z : fundamentalDomain Γ C o) :
    z ∈ fundamentalVertices Γ C o f ↔ klein z ∈ (affineRegion f).extremePoints ℝ := by
  simp only [fundamentalVertices, Set.Finite.mem_toFinset, fundamentalVertexSet, mem_ofPred_eq]

end Vertices

variable [Fintype ι]

/-- The original affine face parameter in Klein coordinates, lifted to the same K. -/
def nativeFaceArc (e : TrueFace f) (t : unitInterval) : fundamentalDomain Γ C o :=
  (fundamentalKleinHomeomorph Γ C o f hmodel).symm
    ⟨AffineMap.lineMap (faceStart f hcompact e) (faceFinish f hcompact e) (t : ℝ),
      (face_isExtreme f e).1 (by
        rw [(face_endpoints_spec f hcompact e).2.2.2]
        exact lineMap_mem_segment ℝ _ _ t.property)⟩

@[simp] lemma klein_nativeFaceArc (e : TrueFace f) (t : unitInterval) :
    klein (nativeFaceArc Γ C o f hcompact hmodel e t) =
      AffineMap.lineMap (faceStart f hcompact e) (faceFinish f hcompact e) (t : ℝ) :=
  fundamentalKleinHomeomorph_symm_coe Γ C o f hmodel _

lemma nativeFaceArc_continuous (e : TrueFace f) :
    Continuous (nativeFaceArc Γ C o f hcompact hmodel e) := by
  apply (fundamentalKleinHomeomorph Γ C o f hmodel).symm.continuous.comp
  exact (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _

lemma nativeFaceArc_injective (e : TrueFace f) :
    Function.Injective (nativeFaceArc Γ C o f hcompact hmodel e) := by
  intro s t he
  have hh := congrArg (fun z : fundamentalDomain Γ C o => klein z) he
  simp only [klein_nativeFaceArc] at hh
  exact Subtype.ext ((AffineMap.lineMap_injective ℝ (face_endpoints_spec f hcompact e).1) hh)

lemma nativeFaceArc_mem (e : TrueFace f) (t : unitInterval) :
    klein (nativeFaceArc Γ C o f hcompact hmodel e t) ∈ e.val := by
  rw [klein_nativeFaceArc, (face_endpoints_spec f hcompact e).2.2.2]
  exact lineMap_mem_segment ℝ _ _ t.property

lemma nativeFaceArc_open (e : TrueFace f) (t : unitInterval) (ht : 0 < t.val ∧ t.val < 1) :
    klein (nativeFaceArc Γ C o f hcompact hmodel e t) ∈ faceOpen f hcompact e := by
  rw [klein_nativeFaceArc]
  exact lineMap_mem_openSegment ℝ _ _ ht

lemma nativeFaceArc_endpoints (e : TrueFace f) :
    nativeFaceArc Γ C o f hcompact hmodel e 0 ∈ fundamentalVertices Γ C o f ∧
      nativeFaceArc Γ C o f hcompact hmodel e 1 ∈ fundamentalVertices Γ C o f := by
  simpa only [mem_fundamentalVertices, klein_nativeFaceArc, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, Set.Icc.coe_zero, Set.Icc.coe_one] using
    And.intro (face_endpoints_spec f hcompact e).2.1 (face_endpoints_spec f hcompact e).2.2.1

lemma nativeFaceArc_range (e : TrueFace f) :
    range (nativeFaceArc Γ C o f hcompact hmodel e) =
      {z : fundamentalDomain Γ C o | klein z ∈ e.val} := by
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact nativeFaceArc_mem Γ C o f hcompact hmodel e t
  · intro z hz
    rw [(face_endpoints_spec f hcompact e).2.2.2, segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, he⟩ := hz
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    apply klein_injective
    simpa only [klein_nativeFaceArc] using he

/-- The actual closed-face image, used to identify paired faces as actual subsets of Q. -/
def projectedFace (e : TrueFace f) : Set (Space Γ C) :=
  fundamentalProjection Γ C o '' {z : fundamentalDomain Γ C o | klein z ∈ e.val}

def projectedNativeFaceArc (e : TrueFace f) : unitInterval → Space Γ C :=
  fundamentalProjection Γ C o ∘ nativeFaceArc Γ C o f hcompact hmodel e

lemma projectedNativeFaceArc_continuous (e : TrueFace f) :
    Continuous (projectedNativeFaceArc Γ C o f hcompact hmodel e) :=
  (continuous_fundamentalProjection Γ C o).comp
    (nativeFaceArc_continuous Γ C o f hcompact hmodel e)

lemma projectedNativeFaceArc_range (e : TrueFace f) :
    range (projectedNativeFaceArc Γ C o f hcompact hmodel e) = projectedFace Γ C o f e := by
  rw [projectedNativeFaceArc, range_comp, nativeFaceArc_range]
  rfl

/-- A finite catalog of genuine projected closed faces, with duplicate seam images identified. -/
def projectedFaceSets : Finset (Set (Space Γ C)) := by
  classical
  exact Finset.univ.image (projectedFace Γ C o f)

abbrev ProjectedFace := ↥(projectedFaceSets Γ C o f)

lemma projectedFace_rep_exists (j : ProjectedFace Γ C o f) :
    ∃ e : TrueFace f, projectedFace Γ C o f e = j.val := by
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp j.property
  exact ⟨e, he⟩

def projectedFaceRep (j : ProjectedFace Γ C o f) : TrueFace f :=
  (projectedFace_rep_exists Γ C o f j).choose

lemma projectedFaceRep_spec (j : ProjectedFace Γ C o f) :
    projectedFace Γ C o f (projectedFaceRep Γ C o f j) = j.val :=
  (projectedFace_rep_exists Γ C o f j).choose_spec

/-- Each selected cell is literally the original qK of one of the genuine native faces. -/
def actualNativeArc (j : ProjectedFace Γ C o f) : unitInterval → Space Γ C :=
  projectedNativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j)

lemma actualNativeArc_continuous (j : ProjectedFace Γ C o f) :
    Continuous (actualNativeArc Γ C o f hcompact hmodel j) :=
  projectedNativeFaceArc_continuous Γ C o f hcompact hmodel _

lemma actualNativeArc_range (j : ProjectedFace Γ C o f) :
    range (actualNativeArc Γ C o f hcompact hmodel j) = j.val := by
  rw [actualNativeArc, projectedNativeFaceArc_range, projectedFaceRep_spec]

include hmodel in
/-- An equality of actual open-face values identifies the whole actual projected faces. -/
lemma projectedFace_eq_of_open_value (hInv : Invariant Γ C)
    (e d : TrueFace f) (z w : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hw : klein w ∈ faceOpen f hcompact d)
    (hp : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) :
    projectedFace Γ C o f e = projectedFace Γ C o f d := by
  suffices h : ∀ e d : TrueFace f, ∀ z w : fundamentalDomain Γ C o,
      klein z ∈ faceOpen f hcompact e → klein w ∈ faceOpen f hcompact d →
      fundamentalProjection Γ C o z = fundamentalProjection Γ C o w →
      projectedFace Γ C o f e ⊆ projectedFace Γ C o f d from
    subset_antisymm (h e d z w hz hw hp) (h d e w z hw hz hp.symm)
  intro e d z w hz hw hp
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp)
  have hmap := true_face_translate_mem Γ C o hInv f hcompact hmodel e z hz γ
    (by simpa only [hγ] using w.property)
  have hface := true_face_translate_subset Γ C o hInv f hcompact hmodel e d z hz γ
    (by simpa only [hγ] using hw)
  rintro p ⟨x, hx, rfl⟩
  refine ⟨⟨γ • x.val, hmap x hx⟩, hface x hx, ?_⟩
  apply Subtype.ext
  exact OrbitSurface.projection_smul Γ γ x



/-- Precisely the actual projected extreme vertices. No new Q zero value is added. -/
def actualVertexValues : Finset (Space Γ C) :=
  vertexValues Γ C o (fundamentalVertices Γ C o f)

abbrev ActualVertex := ↥(actualVertexValues Γ C o f)

lemma actualNativeArc_endpoints (j : ProjectedFace Γ C o f) :
    actualNativeArc Γ C o f hcompact hmodel j 0 ∈
        range (Subtype.val : ActualVertex Γ C o f → Space Γ C) ∧
      actualNativeArc Γ C o f hcompact hmodel j 1 ∈
        range (Subtype.val : ActualVertex Γ C o f → Space Γ C) := by
  classical
  rw [Subtype.range_coe_subtype]
  change fundamentalProjection Γ C o _ ∈ actualVertexValues Γ C o f ∧
    fundamentalProjection Γ C o _ ∈ actualVertexValues Γ C o f
  have hh := nativeFaceArc_endpoints Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j)
  constructor
  · exact Finset.mem_image.mpr ⟨_, hh.1, rfl⟩
  · exact Finset.mem_image.mpr ⟨_, hh.2, rfl⟩

variable [IsCancelSMul Γ ℍ]

lemma actualNativeArc_avoids_vertices (hInv : Invariant Γ C) (hc : IsClosed C)
    (j : ProjectedFace Γ C o f) (t : unitInterval) (ht : 0 < t.val ∧ t.val < 1) :
    actualNativeArc Γ C o f hcompact hmodel j t ∉
      range (Subtype.val : ActualVertex Γ C o f → Space Γ C) := by
  classical
  rintro ⟨v, hv⟩
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp v.property
  have hp : fundamentalProjection Γ C o
      (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j) t) =
      fundamentalProjection Γ C o z := hv.symm.trans he.symm
  have hext := (true_vertices_fiber_invariant Γ C o hInv hc f hcompact hmodel _ _ hp).mpr
    ((mem_fundamentalVertices Γ C o f z).mp hz)
  exact (faceOpen_avoids_extremes f hcompact (projectedFaceRep Γ C o f j)).le_bot
    ⟨nativeFaceArc_open Γ C o f hcompact hmodel _ t ht, hext⟩

/-- Complete open fibers of the selected native arcs; closed endpoint attachments may loop. -/
lemma actualNativeArc_fibers (hInv : Invariant Γ C) (hc : IsClosed C)
    (i j : ProjectedFace Γ C o f) (s t : unitInterval) (ht : 0 < t.val ∧ t.val < 1)
    (he : actualNativeArc Γ C o f hcompact hmodel i s =
      actualNativeArc Γ C o f hcompact hmodel j t) : i = j ∧ s = t := by
  have hs0 : s ≠ 0 := by
    intro hs
    apply actualNativeArc_avoids_vertices Γ C o f hcompact hmodel hInv hc j t ht
    rw [← he, hs]
    exact (actualNativeArc_endpoints Γ C o f hcompact hmodel i).1
  have hs1 : s ≠ 1 := by
    intro hs
    apply actualNativeArc_avoids_vertices Γ C o f hcompact hmodel hInv hc j t ht
    rw [← he, hs]
    exact (actualNativeArc_endpoints Γ C o f hcompact hmodel i).2
  have hs : 0 < s.val ∧ s.val < 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun hh => hs0 (Subtype.ext hh.symm)),
      lt_of_le_of_ne s.property.2 (fun hh => hs1 (Subtype.ext hh))⟩
  have hsi := nativeFaceArc_open Γ C o f hcompact hmodel (projectedFaceRep Γ C o f i) s hs
  have htj := nativeFaceArc_open Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j) t ht
  have hfaces := projectedFace_eq_of_open_value Γ C o f hcompact hmodel hInv
    (projectedFaceRep Γ C o f i) (projectedFaceRep Γ C o f j) _ _ hsi htj he
  rw [projectedFaceRep_spec, projectedFaceRep_spec] at hfaces
  have hij : i = j := Subtype.ext hfaces
  refine ⟨hij, ?_⟩
  subst j
  apply nativeFaceArc_injective Γ C o f hcompact hmodel (projectedFaceRep Γ C o f i)
  exact true_open_face_projection_injective Γ C o hInv f hcompact hmodel
    (projectedFaceRep Γ C o f i) _ _ hsi htj he

omit [IsCancelSMul Γ ℍ] in
include hmodel in
lemma projectedFace_subset_skeleton (e : TrueFace f) :
    projectedFace Γ C o f e ⊆ fundamentalSkeleton Γ C o := by
  rintro p ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  have hh := face_subset_frontier f e hz
  rw [← hmodel] at hh
  change z.val ∈ klein ⁻¹' frontier (klein '' fundamentalDomain Γ C o) at hh
  rwa [preimage_frontier_klein_image] at hh

omit [IsCancelSMul Γ ℍ] in
/-- The original projected full frontier is exactly covered, including every vertex and
all physical and paired seam arcs. This B1 is not redefined as the physical boundary. -/
lemma actualNativeArcs_cover :
    range (Subtype.val : ActualVertex Γ C o f → Space Γ C) ∪
      ⋃ j : ProjectedFace Γ C o f, range (actualNativeArc Γ C o f hcompact hmodel j) =
      fundamentalSkeleton Γ C o := by
  classical
  apply subset_antisymm
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨v, rfl⟩ := hp
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp v.property
      rw [← he]
      refine ⟨z, ?_, rfl⟩
      have hh := (mem_fundamentalVertices Γ C o f z).mp hz
      have hF : klein z ∈ frontier (affineRegion f) := by
        rw [true_faces_frontier_cover f hcompact]
        exact Or.inl hh
      rw [← hmodel] at hF
      change z.val ∈ klein ⁻¹' frontier (klein '' fundamentalDomain Γ C o) at hF
      rwa [preimage_frontier_klein_image] at hF
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      rw [actualNativeArc_range] at hj
      rw [← projectedFaceRep_spec Γ C o f j] at hj
      exact projectedFace_subset_skeleton Γ C o f hmodel _ hj
  · rintro p ⟨z, hz, rfl⟩
    have hF : klein z ∈ frontier (affineRegion f) := by
      rw [← hmodel]
      change z.val ∈ klein ⁻¹' frontier (klein '' fundamentalDomain Γ C o)
      rwa [preimage_frontier_klein_image]
    rw [true_faces_frontier_cover f hcompact] at hF
    rcases hF with hv | he
    · left
      exact ⟨⟨_, Finset.mem_image.mpr ⟨z, (mem_fundamentalVertices Γ C o f z).mpr hv, rfl⟩⟩, rfl⟩
    · right
      obtain ⟨e, he⟩ := mem_iUnion.mp he
      let j : ProjectedFace Γ C o f := ⟨projectedFace Γ C o f e,
        Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [actualNativeArc_range]
      exact ⟨z, faceOpen_subset f hcompact e he, rfl⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
