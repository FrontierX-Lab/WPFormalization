import Papers.WP.Proof.Geometry.RestrictedIncidentUnitLinkChains
import Papers.WP.Proof.Geometry.ActualCompactConvexClosedSeamOrientation

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- Generators use only actual distinct seam faces and their two cyclic endpoint tags. -/
def actualSeamVertexStep (v w : Fin (affineVertices f).card) : Prop :=
  ∃ a b : Fin (affineVertices f).card, a ≠ b ∧
    trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter a) =
      trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter b) ∧
    ¬ (trueFaceProjectionIndex Γ C o f
      (cyclicTrueFace f hcompact (klein o) hcenter a)).val ⊆ boundary Γ C ∧
    ((v = a ∧ w = finRotate (affineVertices f).card b) ∨
      (v = finRotate (affineVertices f).card a ∧ w = b))

lemma cyclicTrueFace_open_eq (i : Fin (affineVertices f).card) :
    faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter i) =
      openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
        (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
  rcases cyclicFace_native_endpoints f hcompact (klein o) hcenter i with h | h
  · simp only [faceOpen, h.1, h.2]
  · simp only [faceOpen, h.1, h.2, openSegment_symm]

/-- Which original cyclic face meets the selected next/previous generator. -/
def incidentGeneratorFace (j : Fin (affineVertices f).card) (b : Bool) :
    Fin (affineVertices f).card := if b then (finRotate (affineVertices f).card).symm j else j

def incidentGeneratorFar (j : Fin (affineVertices f).card) (b : Bool) :
    Fin (affineVertices f).card :=
  if b then (finRotate (affineVertices f).card).symm j else finRotate (affineVertices f).card j

lemma generator_openSegment_face (j : Fin (affineVertices f).card) (b : Bool) :
    openSegment ℝ (orderedAffineVertex f (klein o) hcenter j)
      (orderedAffineVertex f (klein o) hcenter (incidentGeneratorFar f j b)) =
      faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter
        (incidentGeneratorFace f j b)) := by
  rw [cyclicTrueFace_open_eq]
  cases b
  · rfl
  · simp only [incidentGeneratorFace, incidentGeneratorFar, ite_true,
      Equiv.apply_symm_apply, openSegment_symm]

/-- Both possible actual corner generators retain their original adjacent endpoint. -/
def restrictedIncidentGenerator (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) : ℂ :=
  if b then (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2
  else (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1

lemma restrictedIncidentGenerator_eq (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) :
    restrictedIncidentGenerator Γ C o hInv hc f hcompact hmodel hcenter z hz γ b =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hcenter (incidentGeneratorFar f
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) b)) -
        klein z := by cases b <;> rfl

lemma incident_generator_open_face (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (b : Bool) (w : ℍ) (t : ℝ) (ht : 0 < t ∧ t < 1)
    (hw : klein w = klein z + t •
      restrictedIncidentGenerator Γ C o hInv hc f hcompact hmodel hcenter z hz γ b) :
    klein ((γ : Γ)⁻¹ • w) ∈ faceOpen f hcompact
      (cyclicTrueFace f hcompact (klein o) hcenter (incidentGeneratorFace f
        (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) b)) := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  let far := incidentGeneratorFar f j b
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 := by
    change ‖orderedAffineVertex f (klein o) hcenter k‖ ≤ 1
    rw [← klein_orderedFundamentalVertex Γ C o f hmodel hcenter k]
    exact (klein_norm_lt_one _).le
  have hbase : kleinAction g (p j) = klein z := by
    change kleinAction g (orderedAffineVertex f (klein o) hcenter
      (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ)) = _
    rw [← restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ,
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
    rw [hbase, hw, restrictedIncidentGenerator_eq]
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

lemma restricted_shared_direction_generator (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ) (v : ℂ)
    (hvγ : v ∈ positiveCone
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2)
    (hvδ : v ∈ positiveCone
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz δ).1
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz δ).2)
    (hv : v ≠ 0) :
    ∃ (b : Bool) (r : ℝ), 0 < r ∧ v = r •
      restrictedIncidentGenerator Γ C o hInv hc f hcompact hmodel hcenter z hz γ b := by
  rcases shared_cone_direction_eq_generator _ _ _ _ v
    (restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz γ)
    (restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz δ)
    (restrictedIncidentCones_interiors_disjoint Γ C o hInv hc f hcompact hmodel hcenter z hz hne)
    ⟨hvγ, hvδ⟩ hv with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · exact ⟨false, r, hr, he⟩
  · exact ⟨true, r, hr, he⟩

include hInv hc in
omit [DiscreteTopology Γ] in
/-- Every actual pair of distinct projected seam faces has its genuine crossed endpoints. -/
lemma cyclic_paired_endpoint_projections (a b : Fin (affineVertices f).card) (hab : a ≠ b)
    (hs : trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter a) =
      trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter b)) :
    fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter a) =
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter
        (finRotate (affineVertices f).card b)) ∧
    fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter
        (finRotate (affineVertices f).card a)) =
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter b) := by
  let ea := cyclicTrueFace f hcompact (klein o) hcenter a
  let eb := cyclicTrueFace f hcompact (klein o) hcenter b
  let t : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let z := nativeFaceArc Γ C o f hcompact hmodel ea t
  have hz := nativeFaceArc_open Γ C o f hcompact hmodel ea t (by
    constructor <;> norm_num [t])
  obtain ⟨w, ⟨hp, hw⟩, _⟩ := projected_face_unique_preimage Γ C o hInv hc
    f hcompact hmodel ea eb z hz (congrArg Subtype.val hs).symm
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp.symm)
  have hγ0 : γ ≠ 1 := by
    intro he
    have hzw : z = w := Subtype.ext (by simpa only [he, one_smul] using hγ)
    have hedge : ea ≠ eb := fun hh => hab (cyclicTrueFace_injective f hcompact
      (klein o) hcenter hh)
    have hze : klein z ∈ faceOpen f hcompact eb := by rw [hzw]; exact hw
    exact (faceOpen_disjoint f hcompact ea eb hedge).le_bot ⟨hz, hze⟩
  have hpair := cyclic_deck_endpoints_reverse Γ C o hInv f hcompact hmodel hcenter a b
    z.val hz γ hγ0 (by simpa only [hγ] using hw)
  have transport (i j : Fin (affineVertices f).card)
      (he : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hcenter i) =
          orderedAffineVertex f (klein o) hcenter j) :
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) =
        fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter j) := by
    have hz : γ • (orderedFundamentalVertex Γ C o f hmodel hcenter i).val =
        (orderedFundamentalVertex Γ C o f hmodel hcenter j).val := by
      apply klein_injective
      calc
        klein (γ • (orderedFundamentalVertex Γ C o f hmodel hcenter i).val) =
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
              (klein (orderedFundamentalVertex Γ C o f hmodel hcenter i)) :=
          (kleinAction_klein _ _).symm
        _ = klein (orderedFundamentalVertex Γ C o f hmodel hcenter j) := by
          rw [klein_orderedFundamentalVertex, klein_orderedFundamentalVertex]
          exact he
    apply Subtype.ext
    change OrbitSurface.projection Γ _ = OrbitSurface.projection Γ _
    rw [← hz, OrbitSurface.projection_smul]
  exact ⟨transport _ _ hpair.1, transport _ _ hpair.2⟩

include hInv hc in
omit [DiscreteTopology Γ] in
lemma actualSeamVertexStep_projection {v w : Fin (affineVertices f).card}
    (h : actualSeamVertexStep Γ C o f hcompact hcenter v w) :
    fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter v) =
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter w) := by
  obtain ⟨a, b, hab, hs, _, hvw⟩ := h
  have hp := cyclic_paired_endpoint_projections Γ C o hInv hc f hcompact hmodel hcenter a b hab hs
  rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp.1
  · exact hp.2

/-- A shared actual unit ray supplies an actual nonzero common-chart point on both open faces. -/
lemma restricted_linked_open_face_lifts (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ)
    (hlink : (restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ ∩
      restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz δ).Nonempty) :
    ∃ (b c : Bool) (w : ℍ),
      klein ((γ : Γ)⁻¹ • w) ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter
        (incidentGeneratorFace f
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) b)) ∧
      klein ((δ : Γ)⁻¹ • w) ∈ faceOpen f hcompact (cyclicTrueFace f hcompact (klein o) hcenter
        (incidentGeneratorFace f
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz δ) c)) := by
  obtain ⟨v, hvγ, hvδ⟩ := hlink
  have hv : v ≠ 0 := by
    intro he
    have hh := hvγ.1
    simp only [he, mem_sphere_zero_iff_norm, norm_zero, zero_ne_one] at hh
  obtain ⟨b, r, hr, hvr⟩ := restricted_shared_direction_generator Γ C o hInv hc f
    hcompact hmodel hcenter z hz γ δ hne v hvγ.2 hvδ.2 hv
  obtain ⟨c, s, hs, hvs⟩ := restricted_shared_direction_generator Γ C o hInv hc f
    hcompact hmodel hcenter z hz δ γ (Ne.symm hne) v hvδ.2 hvγ.2 hv
  obtain ⟨ε, hε, hdisk, _, _⟩ := exists_restricted_incident_common_chart_radius Γ C o hInv hc
    f hcompact hmodel hcenter z hz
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
  · apply incident_generator_open_face Γ C o hInv hc f hcompact hmodel hcenter z hz γ b w
      (t * (r/d)) (coeff r hr (by dsimp [d]; linarith))
    rw [hw]
    dsimp only [x]
    rw [hvr, smul_smul, smul_smul]
    congr 2
    ring
  · apply incident_generator_open_face Γ C o hInv hc f hcompact hmodel hcenter z hz δ c w
      (t * (s/d)) (coeff s hs (by dsimp [d]; linarith))
    rw [hw]
    dsimp only [x]
    rw [hvs, smul_smul, smul_smul]
    congr 2
    ring

set_option maxHeartbeats 1600000 in
-- The finite actual witness includes several dependent Klein/face subtype conversions.
/-- Consecutive tiles in the true link give a crossed actual seam endpoint generator. -/
theorem restricted_linked_indices_seam_step (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) (hne : γ ≠ δ)
    (hlink : (restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ ∩
      restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz δ).Nonempty) :
    actualSeamVertexStep Γ C o f hcompact hcenter
      (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ)
      (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz δ) := by
  obtain ⟨b, c, w, ha, hb⟩ := restricted_linked_open_face_lifts Γ C o hInv hc f hcompact
    hmodel hcenter z hz γ δ hne hlink
  let jγ := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let jδ := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz δ
  let a := incidentGeneratorFace f jγ b
  let d := incidentGeneratorFace f jδ c
  let ea := cyclicTrueFace f hcompact (klein o) hcenter a
  let ed := cyclicTrueFace f hcompact (klein o) hcenter d
  have memK (v : ℍ) (e : TrueFace f) (he : klein v ∈ faceOpen f hcompact e) :
      v ∈ fundamentalDomain Γ C o := by
    have hm := (face_isExtreme f e).1 (faceOpen_subset f hcompact e he)
    rw [← hmodel] at hm
    exact klein_injective.mem_set_image.mp hm
  let u : fundamentalDomain Γ C o := ⟨(γ : Γ)⁻¹ • w, memK _ ea ha⟩
  let v : fundamentalDomain Γ C o := ⟨(δ : Γ)⁻¹ • w, memK _ ed hb⟩
  have hp : fundamentalProjection Γ C o u = fundamentalProjection Γ C o v := by
    apply Subtype.ext
    exact (OrbitSurface.projection_smul Γ (γ : Γ)⁻¹ w).trans
      (OrbitSurface.projection_smul Γ (δ : Γ)⁻¹ w).symm
  have huv : u ≠ v := by
    intro he
    have hePoint : (γ : Γ)⁻¹ • w = (δ : Γ)⁻¹ • w := congrArg Subtype.val he
    have hh := IsCancelSMul.right_cancel (γ : Γ)⁻¹ (δ : Γ)⁻¹ w hePoint
    exact hne (Subtype.ext (inv_injective hh))
  have had : a ≠ d := by
    intro he
    have hbe : klein v ∈ faceOpen f hcompact ea := by
      change klein ((δ : Γ)⁻¹ • w) ∈ faceOpen f hcompact
        (cyclicTrueFace f hcompact (klein o) hcenter a)
      rw [he]
      exact hb
    exact huv (true_open_face_projection_injective Γ C o hInv f hcompact hmodel ea u v ha hbe hp)
  have hs : trueFaceProjectionIndex Γ C o f ea = trueFaceProjectionIndex Γ C o f ed :=
    Subtype.ext (projectedFace_eq_of_open_value Γ C o f hcompact hmodel hInv ea ed u v ha hb hp)
  have hphys : ¬ (trueFaceProjectionIndex Γ C o f ea).val ⊆ boundary Γ C := by
    intro h
    have hub := (projected_face_physical_iff Γ C o hInv hconv ho hgeo
      f hcompact hmodel ea u ha).mp h
    exact huv ((true_physical_open_face_fiber Γ C o hInv hconv ho hgeo
      f hcompact hmodel ea u v ha hub).mp hp).symm
  let β : Γ := (δ : Γ)⁻¹ * (γ : Γ)
  have hβ : β ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he).symm)
  have hβu : β • u.val = v.val := by
    change ((δ : Γ)⁻¹ * (γ : Γ)) • ((γ : Γ)⁻¹ • w) = (δ : Γ)⁻¹ • w
    rw [mul_smul, smul_inv_smul]
  have hpair := cyclic_deck_endpoints_reverse Γ C o hInv f hcompact hmodel hcenter a d u.val
    ha β hβ (by rw [hβu]; exact hb)
  have htransport : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (β : SL(2, ℝ)))
      (orderedAffineVertex f (klein o) hcenter jγ) =
        orderedAffineVertex f (klein o) hcenter jδ := by
    rw [← restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ,
      kleinAction_klein,
      ← restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz δ]
    change klein (((δ : Γ)⁻¹ * (γ : Γ)) • ((γ : Γ)⁻¹ • z.val)) = klein ((δ : Γ)⁻¹ • z.val)
    rw [mul_smul, smul_inv_smul]
  refine ⟨a, d, had, hs, hphys, ?_⟩
  cases b
  · left
    refine ⟨rfl, ?_⟩
    exact orderedAffineVertex_injective f (klein o) hcenter (htransport.symm.trans hpair.1)
  · right
    have hnext : finRotate (affineVertices f).card a = jγ :=
      (finRotate (affineVertices f).card).apply_symm_apply jγ
    refine ⟨hnext.symm, ?_⟩
    apply orderedAffineVertex_injective f (klein o) hcenter
    rw [← hnext] at htransport
    exact htransport.symm.trans hpair.2

end WP.Geometry.HyperbolicModel.ConvexDomain
