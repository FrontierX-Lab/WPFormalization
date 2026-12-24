import Papers.WP.Proof.Geometry.RealIncidentSeamDirections

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))

/-- A genuine endpoint identification along an ENTIRE original nonunit cyclic contact.
Only REAL domain points occur in this relation; adjacent chord endpoints may be ideal. -/
def realSeamEndpointStep (x y : fundamentalDomain Γ C o) : Prop :=
  ∃ (i : Fin (affineVertices f).card) (a : Γ), a ≠ 1 ∧
    closedRelativeDeckContact Γ o f a = segment ℝ
      (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    (klein x = orderedAffineVertex f (klein o) hcenter i ∨
      klein x = orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    y.val = a⁻¹ • x.val

/-- Actual real side gluing, including endpoints, using the ENTIRE original contact. -/
def realCyclicSideStep (x y : fundamentalDomain Γ C o) : Prop :=
  ∃ (i : Fin (affineVertices f).card) (a : Γ), a ≠ 1 ∧
    closedRelativeDeckContact Γ o f a = segment ℝ
      (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    klein x ∈ segment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    y.val = a⁻¹ • x.val

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma realSeamEndpointStep_side {x y : fundamentalDomain Γ C o}
    (h : realSeamEndpointStep Γ C o f hcenter x y) :
    realCyclicSideStep Γ C o f hcenter x y := by
  obtain ⟨i, a, ha, hcontact, hx, he⟩ := h
  refine ⟨i, a, ha, hcontact, ?_, he⟩
  rcases hx with hx | hx
  · rw [hx]; exact left_mem_segment ℝ _ _
  · rw [hx]; exact right_mem_segment ℝ _ _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma realCyclicSideStep_projection {x y : fundamentalDomain Γ C o}
    (h : realCyclicSideStep Γ C o f hcenter x y) :
    fundamentalProjection Γ C o x = fundamentalProjection Γ C o y := by
  obtain ⟨_i, a, _ha, _hcontact, _hx, he⟩ := h
  apply Subtype.ext
  change OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val
  rw [he, OrbitSurface.projection_smul]

omit [DiscreteTopology Γ] in
include hclosure hcompact in
/-- Two TRUE adjacent extreme endpoints on an original bisector give its WHOLE actual
cyclic side, not an assumed side label. Redundant comparison labels cause no extra edge. -/
lemma real_contact_eq_cyclic_chord (i : Fin (affineVertices f).card) (a : Γ) (ha : a ≠ 1)
    (hleft : kleinDistanceForm o (a • o) (orderedAffineVertex f (klein o) hcenter i) = 0)
    (hright : kleinDistanceForm o (a • o)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) = 0) :
    closedRelativeDeckContact Γ o f a = segment ℝ
      (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
  let p := orderedAffineVertex f (klein o) hcenter
  let next := finRotate (affineVertices f).card
  have hpi := orderedAffineVertex_extreme f (klein o) hcenter i
  have hpni := orderedAffineVertex_extreme f (klein o) hcenter (next i)
  have hne := orderedAffineVertex_adjacent_ne f hcompact (klein o) hcenter i
  have hA : p i ∈ closedRelativeDeckContact Γ o f a := ⟨hpi.1, hleft⟩
  have hB : p (next i) ∈ closedRelativeDeckContact Γ o f a := ⟨hpni.1, hright⟩
  obtain ⟨j, hj⟩ := nontrivial_relative_contact_is_cyclic_side Γ C o f hcompact hcenter
    hclosure a ha ⟨p i, hA, p (next i), hB, hne⟩
  have hiS : p i ∈ segment ℝ (p j) (p (next j)) := hj ▸ hA
  have hniS : p (next i) ∈ segment ℝ (p j) (p (next j)) := hj ▸ hB
  have hJ := orderedAffineVertex_extreme f (klein o) hcenter j
  have hNJ := orderedAffineVertex_extreme f (klein o) hcenter (next j)
  have hAends := (mem_extremePoints_iff_forall_segment.mp hpi).2 _ hJ.1 _ hNJ.1 hiS
  have hBends := (mem_extremePoints_iff_forall_segment.mp hpni).2 _ hJ.1 _ hNJ.1 hniS
  rw [hj]
  rcases hAends with hAends | hAends <;> rcases hBends with hBends | hBends
  · exact False.elim (hne (hAends.symm.trans hBends))
  · rw [← hAends, ← hBends]
  · rw [← hAends, ← hBends, segment_symm]
  · exact False.elim (hne (hAends.symm.trans hBends))

omit [IsCancelSMul Γ ℍ] in
/-- The actual inverse incident point; this is a real metric point, not an ideal lift. -/
def realIncidentPoint (z : fundamentalDomain Γ C o) (a : incidentTiles Γ o z.val) :
    fundamentalDomain Γ C o :=
  ⟨(a : Γ)⁻¹ • z.val,
    mem_smul_set_iff_inv_smul_mem.mp ((mem_incidentTiles Γ o z.val a).mp a.property),
    hInv _ _ z.property.2⟩

include hcompact in
/-- A shared actual ray gives the genuine original cyclic-contact ENDPOINT step. -/
theorem real_linked_incident_endpoint_step (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ)
    (hlink : (realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ ∩
      realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).Nonempty) :
    realSeamEndpointStep Γ C o f hcenter
      (realIncidentPoint Γ C o hInv z γ) (realIncidentPoint Γ C o hInv z δ) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨b, c, w, hγ, hδ⟩ := real_linked_open_face_lifts Γ C o hInv f hcenter
    hclosure hpoint hsub hcompact z hz γ δ hne hlink
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  let i := incidentGeneratorFace f j b
  let e := cyclicTrueFace f hcompact (klein o) hcenter i
  have memD (t : ℍ) (d : TrueFace f) (ht : klein t ∈ faceOpen f hcompact d) :
      t ∈ fundamentalDomain Γ C o :=
    (hpoint t).mpr ((face_isExtreme f d).1 (faceOpen_subset f hcompact d ht))
  let u : fundamentalDomain Γ C o := ⟨(γ : Γ)⁻¹ • w, memD _ e hγ⟩
  let v : fundamentalDomain Γ C o := ⟨(δ : Γ)⁻¹ • w, memD _ _ hδ⟩
  let a : Γ := (γ : Γ)⁻¹ * (δ : Γ)
  have ha : a ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he))
  have hav : a⁻¹ • u.val = v.val := by
    change ((γ : Γ)⁻¹ * (δ : Γ))⁻¹ • ((γ : Γ)⁻¹ • w) = (δ : Γ)⁻¹ • w
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have hcontact : u.val ∈ restrictedContact Γ C o a := by
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨u.property, mem_smul_set_iff_inv_smul_mem.mpr (hav ▸ v.property)⟩
  have hopen : klein u ∈ openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
    rw [← cyclicTrueFace_open_eq (o := o) (f := f) (hcompact := hcompact)
      (hcenter := hcenter) i]
    exact hγ
  have hle := deck_nonpos_on_true_relative_closure Γ C o f hclosure a
  have hzeros := distanceForm_zero_endpoints_of_openSegment o (a • o) _ _ (klein u) hopen
    (hle _ (orderedAffineVertex_extreme f (klein o) hcenter i).1)
    (hle _ (orderedAffineVertex_extreme f (klein o) hcenter
      (finRotate (affineVertices f).card i)).1)
    ((dist_eq_iff_kleinDistanceForm_zero o (a • o) u).mp hcontact.2.2)
  refine ⟨i, a, ha, real_contact_eq_cyclic_chord Γ C o f hcenter hclosure hcompact
    i a ha hzeros.1 hzeros.2, ?_, ?_⟩
  · have hj := realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
    change klein ((γ : Γ)⁻¹ • z.val) = _ at hj
    cases b
    · exact Or.inl hj
    · exact Or.inr (by simpa only [realIncidentPoint, i, j, incidentGeneratorFace, ite_true,
        Equiv.apply_symm_apply] using hj)
  · change (δ : Γ)⁻¹ • z.val = ((γ : Γ)⁻¹ * (δ : Γ))⁻¹ • ((γ : Γ)⁻¹ • z.val)
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]

variable (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)

include hclosure hpoint hsub hcompact hc hconv ho hgeo in
/-- The true finite incident chain is a chain of actual endpoint gluings. -/
theorem real_incident_points_endpoint_eqvGen (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) :
    EqvGen (realSeamEndpointStep Γ C o f hcenter)
      (realIncidentPoint Γ C o hInv z γ) (realIncidentPoint Γ C o hInv z δ) := by
  have hchain := real_incident_unitLink_chain Γ C o hInv hc f hcenter hclosure hpoint hsub
    hcompact hconv ho hgeo z hz γ δ
  induction hchain using TransGen.trans_induction_on with
  | @single a b hab =>
    by_cases he : a = b
    · subst b; exact EqvGen.refl _
    · exact EqvGen.rel _ _ (real_linked_incident_endpoint_step Γ C o hInv f hcenter
        hclosure hpoint hsub hcompact z hz a b he hab)
  | trans _ _ hab hbc => exact EqvGen.trans _ _ _ hab hbc

include hInv hclosure hpoint hsub hcompact hc hconv ho hgeo in
/-- ALL actual-H vertex fibers are generated by true cyclic seam endpoint steps.
No ideal vertex is assigned an H point, and no arbitrary deck contact is assumed generated. -/
theorem real_vertex_projection_iff_endpoint_eqvGen (x y : fundamentalDomain Γ C o)
    (hx : klein x ∈ (affineRegion f).extremePoints ℝ) :
    fundamentalProjection Γ C o x = fundamentalProjection Γ C o y ↔
      EqvGen (realSeamEndpointStep Γ C o f hcenter) x y := by
  constructor
  · intro hp
    obtain ⟨a, ha, hy⟩ := (fundamental_projection_fiber_contact Γ C o hInv x y).mp hp
    have hunit : (1 : Γ) ∈ incidentTiles Γ o x.val := by
      rw [mem_incidentTiles, dirichletTile]
      simpa only [one_smul] using x.property.1
    have haI : a ∈ incidentTiles Γ o x.val :=
      (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 a).mpr ha.2.2
    let one : incidentTiles Γ o x.val := ⟨1, hunit⟩
    let aa : incidentTiles Γ o x.val := ⟨a, haI⟩
    have hOne : realIncidentPoint Γ C o hInv x one = x :=
      Subtype.ext (by simp only [realIncidentPoint, one, inv_one, one_smul])
    have hA : realIncidentPoint Γ C o hInv x aa = y := Subtype.ext hy.symm
    have he := real_incident_points_endpoint_eqvGen Γ C o hInv f hcenter hclosure hpoint hsub
      hcompact hc hconv ho hgeo x hx one aa
    rwa [hOne, hA] at he
  · intro h
    clear hx
    induction h with
    | rel a b hab =>
      exact realCyclicSideStep_projection Γ C o f hcenter
        (realSeamEndpointStep_side Γ C o f hcenter hab)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

end WP.Geometry.HyperbolicModel.ConvexDomain
