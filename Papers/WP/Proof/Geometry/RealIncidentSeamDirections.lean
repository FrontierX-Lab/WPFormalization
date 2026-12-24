import Papers.WP.Proof.Geometry.ActualFiniteCutLocalFans
import Papers.WP.Proof.Geometry.ActualSeamEndpointRelations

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

include hcompact in
/-- Genuine interior disjointness comes from the original deck tiles, not a cone table. -/
theorem realIncidentCones_interiors_disjoint (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    Pairwise (fun γ δ : incidentTiles Γ o z.val =>
      Disjoint (interior (positiveCone
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2))
      (interior (positiveCone
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).1
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).2))) := by
  obtain ⟨ε, hε, hdisk, hgerms, _⟩ :=
    exists_real_incident_common_chart_radius Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
  let rays := realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro v hγ hδ
  obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v ε hε
  let x := klein z + t • v
  have hxnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hdisk hx
  let w : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxnorm⟩
  have hw : klein w = x := klein_inverseKlein x hxnorm
  have hint (η : incidentTiles Γ o z.val)
      (hη : v ∈ interior (positiveCone (rays η).1 (rays η).2)) :
      w ∈ interior (dirichletTile Γ o (η : Γ)) := by
    let O : Set ℂ := ball (klein z) ε ∩ (fun y : ℂ => y - klein z) ⁻¹'
      interior (positiveCone (rays η).1 (rays η).2)
    have ho : IsOpen O := isOpen_ball.inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
    have hsub : O ⊆ klein '' ((η : Γ) • fundamentalDomain Γ C o) :=
      fun y hy => (hgerms η y hy.1).mpr (interior_subset hy.2)
    have hpre : klein ⁻¹' O ⊆ dirichletTile Γ o (η : Γ) := by
      intro y hy
      obtain ⟨a, ha, he⟩ := hsub hy
      have hay : a = y := klein_injective he
      exact (restrictedTile_eq Γ C o hInv η ▸ (hay ▸ ha)).2
    have hopen : IsOpen (klein ⁻¹' O) := ho.preimage continuous_klein
    have hwO : w ∈ klein ⁻¹' O := by
      change klein w ∈ O
      rw [hw]
      refine ⟨hx, ?_⟩
      change x - klein z ∈ interior (positiveCone (rays η).1 (rays η).2)
      dsimp only [x]
      rw [add_sub_cancel_left]
      exact positive_smul_mem_cone_interior _ _ v t ht hη
    exact interior_maximal hpre hopen hwO
  exact Set.disjoint_left.mp
    (interiors_dirichletTiles_disjoint Γ o (fun he => hne (Subtype.ext he)))
    (hint γ hγ) (hint δ hδ)


variable [Fintype ι]

/-- Both possible actual corner generators retain their original adjacent endpoint. -/
def realIncidentGenerator (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) : ℂ :=
  if b then (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2
  else (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1

omit [IsCancelSMul Γ ℍ] in
lemma realIncidentGenerator_eq (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) :
    realIncidentGenerator Γ C o hInv f hcenter hclosure hpoint hsub z hz γ b =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hcenter (incidentGeneratorFar f
          (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) b)) -
        klein z := by cases b <;> rfl

omit [IsCancelSMul Γ ℍ] in
lemma real_incident_generator_open_face (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) (w : ℍ) (t : ℝ) (ht : 0 < t ∧ t < 1)
    (hw : klein w = klein z + t •
      realIncidentGenerator Γ C o hInv f hcenter hclosure hpoint hsub z hz γ b) :
    klein ((γ : Γ)⁻¹ • w) ∈ faceOpen f hcompact
      (cyclicTrueFace f hcompact (klein o) hcenter (incidentGeneratorFace f
        (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) b)) := by
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  let far := incidentGeneratorFar f j b
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme f (klein o) hcenter k).1
  have hbase : kleinAction g (p j) = klein z := by
    change kleinAction g (orderedAffineVertex f (klein o) hcenter
      (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ)) = _
    rw [← realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ,
      kleinAction_klein]
    change klein ((γ : Γ) • ((γ : Γ)⁻¹ • z.val)) = klein z
    rw [smul_inv_smul]
  have hne : p j ≠ p far := by
    cases b
    · exact orderedAffineVertex_adjacent_ne f hcompact (klein o) hcenter j
    · intro he
      have hh := orderedAffineVertex_adjacent_ne f hcompact (klein o) hcenter
        ((finRotate (affineVertices f).card).symm j)
      rw [Equiv.apply_symm_apply] at hh
      exact hh he.symm
  have himg : ‖kleinAction g (p far)‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk g (by simpa only [mem_closedBall_zero_iff] using hn far)
    simpa only [mem_closedBall_zero_iff] using hh
  have hneq : kleinAction g (p j) ≠ kleinAction g (p far) :=
    fun he => hne (kleinAction_injOn_closedDisk g (by simpa using hn j)
      (by simpa using hn far) he)
  have hseg : klein w ∈ openSegment ℝ (kleinAction g (p j)) (kleinAction g (p far)) := by
    rw [hbase, hw, realIncidentGenerator_eq]
    refine ⟨1-t, t, by linarith, ht.1, by ring, ?_⟩
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hback := kleinAction_mem_openSegment g⁻¹ (kleinAction g (p j))
    (kleinAction g (p far)) (klein w) (by rw [hbase]; exact (klein_norm_lt_one z).le)
      himg hneq hseg
  rw [kleinAction_inv_closedDisk g (by simpa using hn j),
    kleinAction_inv_closedDisk g (by simpa using hn far)] at hback
  have hact : kleinAction g⁻¹ (klein w) = klein ((γ : Γ)⁻¹ • w) := by
    rw [← map_inv, kleinAction_klein]
    rfl
  rw [hact] at hback
  rwa [generator_openSegment_face] at hback

omit [Fintype ι] in
include hcompact in
lemma real_shared_direction_generator (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ) (v : ℂ)
    (hvγ : v ∈ positiveCone
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2)
    (hvδ : v ∈ positiveCone
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).1
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).2)
    (hv : v ≠ 0) :
    ∃ (b : Bool) (r : ℝ), 0 < r ∧ v = r •
      realIncidentGenerator Γ C o hInv f hcenter hclosure hpoint hsub z hz γ b := by
  rcases shared_cone_direction_eq_generator _ _ _ _ v
    (realIncidentRays_cross_pos Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz γ)
    (realIncidentRays_cross_pos Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz δ)
    (realIncidentCones_interiors_disjoint Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
      hne)
    ⟨hvγ, hvδ⟩ hv with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · exact ⟨false, r, hr, he⟩
  · exact ⟨true, r, hr, he⟩


include hcompact in
/-- A shared actual unit ray supplies an actual nonzero common-chart point on both open faces. -/
lemma real_linked_open_face_lifts (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ)
    (hlink : (realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ ∩
      realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).Nonempty) :
    ∃ (b c : Bool) (w : ℍ),
      klein ((γ : Γ)⁻¹ • w) ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter
        (incidentGeneratorFace f
          (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) b)) ∧
      klein ((δ : Γ)⁻¹ • w) ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter
        (incidentGeneratorFace f
          (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz δ) c)) := by
  obtain ⟨v, hvγ, hvδ⟩ := hlink
  have hv : v ≠ 0 := by
    intro he
    have hh := hvγ.1
    simp only [he, mem_sphere_zero_iff_norm, norm_zero, zero_ne_one] at hh
  obtain ⟨b, r, hr, hvr⟩ := real_shared_direction_generator Γ C o hInv f hcenter
    hclosure hpoint hsub hcompact z hz γ δ hne v hvγ.2 hvδ.2 hv
  obtain ⟨c, s, hs, hvs⟩ := real_shared_direction_generator Γ C o hInv f hcenter
    hclosure hpoint hsub hcompact z hz δ γ (Ne.symm hne) v hvδ.2 hvγ.2 hv
  obtain ⟨ε, hε, hdisk, _, _⟩ := exists_real_incident_common_chart_radius Γ C o hInv
    f hcenter hclosure hpoint hsub hcompact z hz
  let d := r + s + 1
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨t, ht, ht1, hx⟩ := exists_small_segment_parameter (klein z) (d⁻¹ • v) ε hε
  let x := klein z + t • (d⁻¹ • v)
  have hxn : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hdisk hx
  let w : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxn⟩
  have hw : klein w = x := klein_inverseKlein x hxn
  have coeff (u : ℝ) (hu : 0 < u) (hud : u < d) : 0 < t * (u/d) ∧ t * (u/d) < 1 := by
    have hratio : 0 < u/d ∧ u/d < 1 := ⟨div_pos hu hd, (div_lt_one hd).mpr hud⟩
    exact ⟨mul_pos ht hratio.1,
      (mul_lt_mul_of_pos_left hratio.2 ht).trans (by simpa only [mul_one] using ht1)⟩
  refine ⟨b, c, w, ?_, ?_⟩
  · apply real_incident_generator_open_face Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
      γ b w
      (t * (r/d)) (coeff r hr (by dsimp [d]; linarith))
    rw [hw]
    dsimp only [x]
    rw [hvr, smul_smul, smul_smul]
    congr 2
    ring
  · apply real_incident_generator_open_face Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
      δ c w
      (t * (s/d)) (coeff s hs (by dsimp [d]; linarith))
    rw [hw]
    dsimp only [x]
    rw [hvs, smul_smul, smul_smul]
    congr 2
    ring


end WP.Geometry.HyperbolicModel.ConvexDomain
