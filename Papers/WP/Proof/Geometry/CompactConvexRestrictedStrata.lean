import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Geometry.ActualNearestOrbitSites
import Papers.WP.Proof.Geometry.KleinBisectorRigidity
import Papers.WP.Proof.Geometry.ActualIncidentCyclicNeighbors
import Papers.WP.Proof.Geometry.ActualFreeSidePairing

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)

/-- The genuine metric contact, cut by this same original invariant C. -/
def restrictedContact (γ : Γ) : Set ℍ := C ∩ dirichletContact Γ o γ

lemma smul_domain_eq (hInv : Invariant Γ C) (γ : Γ) : γ • C = C := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hInv γ w hw
  · intro hz
    exact ⟨γ⁻¹ • z, hInv γ⁻¹ z hz, smul_inv_smul _ _⟩

lemma restrictedContact_eq_overlap (hInv : Invariant Γ C) (γ : Γ) :
    restrictedContact Γ C o γ = fundamentalDomain Γ C o ∩ γ • fundamentalDomain Γ C o := by
  rw [restrictedContact, dirichletContact_eq_cell_inter_translate]
  ext z
  simp only [mem_inter_iff, mem_smul_set_iff_inv_smul_mem, fundamentalDomain]
  constructor
  · rintro ⟨hzC, hzD, hzγ⟩
    exact ⟨⟨hzD, hzC⟩, hzγ, hInv γ⁻¹ z hzC⟩
  · rintro ⟨⟨hzD, hzC⟩, hzγ, _⟩
    exact ⟨hzC, hzD, hzγ⟩

/-- The whole original inverse action pairs the whole restricted contact, including endpoints. -/
lemma inv_smul_restrictedContact (hInv : Invariant Γ C) (γ : Γ) :
    γ⁻¹ • restrictedContact Γ C o γ = restrictedContact Γ C o γ⁻¹ := by
  rw [restrictedContact, smul_set_inter, smul_domain_eq Γ C hInv,
    inv_smul_dirichletContact]
  rfl

lemma fundamental_projection_fiber_contact (hInv : Invariant Γ C)
    (z w : fundamentalDomain Γ C o) :
    fundamentalProjection Γ C o z = fundamentalProjection Γ C o w ↔
      ∃ γ : Γ, z.val ∈ restrictedContact Γ C o γ ∧ w.val = γ⁻¹ • z.val := by
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp)
    refine ⟨a⁻¹, ?_, by simpa only [inv_inv] using ha.symm⟩
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨z.property, mem_smul_set_iff_inv_smul_mem.mpr
      (by simpa only [inv_inv, ha] using w.property)⟩
  · rintro ⟨γ, _, hw⟩
    apply Subtype.ext
    change OrbitSurface.projection Γ z = OrbitSurface.projection Γ w
    rw [hw, OrbitSurface.projection_smul]

variable [DiscreteTopology Γ]

/-- A full actual orbit meets every compact geometric set at only finitely many group indices. -/
lemma compact_orbit_movers_finite (A : Set ℍ) (hA : IsCompact A) (z : ℍ) :
    Set.Finite {γ : Γ | γ • z ∈ A} := by
  obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_closedBall_lt 0 z
  apply (boundedMovers_finite Γ z R).subset
  intro γ hγ
  have hh : dist (γ • z) z ≤ R := hAR hγ
  change dist z (γ • z) ≤ 2 * R
  rw [dist_comm]
  linarith

/-- All original nonempty contacts meeting compact K form a genuinely finite catalog. -/
theorem restrictedContacts_finite (hInv : Invariant Γ C) (hQ : IsCompact (imageDomain Γ C)) :
    Set.Finite {γ : Γ | (restrictedContact Γ C o γ).Nonempty} := by
  obtain ⟨R, _, hKR⟩ := (fundamentalDomain_compact Γ C o hInv hQ).isBounded.subset_closedBall_lt 0 o
  apply (boundedMovers_finite Γ o R).subset
  rintro γ ⟨z, hzC, hzD, he⟩
  have hz : z ∈ fundamentalDomain Γ C o := ⟨hzD, hzC⟩
  have hh : dist z o ≤ R := hKR hz
  have htri := dist_triangle o z (γ • o)
  change dist o (γ • o) ≤ 2 * R
  rw [← he, dist_comm o z] at htri
  linarith

/-- Every actual qK fiber is finite. No finite-fiber property is supplied as an input. -/
theorem fundamental_fiber_finite (hInv : Invariant Γ C)
    (hQ : IsCompact (imageDomain Γ C)) (p : Space Γ C) :
    Set.Finite {z : fundamentalDomain Γ C o | fundamentalProjection Γ C o z = p} := by
  obtain ⟨x, hx⟩ := fundamentalProjection_surjective Γ C o hInv p
  have hmove := compact_orbit_movers_finite Γ _ (fundamentalDomain_compact Γ C o hInv hQ) x
  have himage := hmove.image (fun γ : Γ => γ • x.val)
  apply (himage.preimage (f := (Subtype.val : fundamentalDomain Γ C o → ℍ))
    Subtype.val_injective.injOn).subset
  intro z hz
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ x z).mp
    (congrArg Subtype.val (hx.trans hz.symm))
  refine ⟨γ, ?_, hγ⟩
  change γ • x.val ∈ fundamentalDomain Γ C o
  rw [hγ]
  exact z.property

/-- These are actual Q values of the original finite geometric vertices. -/
def vertexValues (V : Finset (fundamentalDomain Γ C o)) : Finset (Space Γ C) := by
  classical
  exact V.image (fundamentalProjection Γ C o)

/-- All representatives in K of those same zero values, before any interval subdivision. -/
def liftedVertexSet (V : Finset (fundamentalDomain Γ C o)) : Set (fundamentalDomain Γ C o) :=
  fundamentalProjection Γ C o ⁻¹' (vertexValues Γ C o V : Set (Space Γ C))

lemma liftedVertexSet_finite (hInv : Invariant Γ C) (hQ : IsCompact (imageDomain Γ C))
    (V : Finset (fundamentalDomain Γ C o)) : (liftedVertexSet Γ C o V).Finite := by
  classical
  have he : liftedVertexSet Γ C o V =
      ⋃ p ∈ (vertexValues Γ C o V : Set (Space Γ C)),
        {z : fundamentalDomain Γ C o | fundamentalProjection Γ C o z = p} := by
    ext z
    simp only [liftedVertexSet, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun hz => ⟨_, hz, rfl⟩, fun ⟨p, hp, he⟩ => he ▸ hp⟩
  rw [he]
  exact (vertexValues Γ C o V).finite_toSet.biUnion fun p _ =>
    fundamental_fiber_finite Γ C o hInv hQ p

omit [DiscreteTopology Γ] in
/-- Saturation does not add any Q zero value. -/
lemma liftedVertexSet_image (V : Finset (fundamentalDomain Γ C o)) :
    fundamentalProjection Γ C o '' liftedVertexSet Γ C o V =
      (vertexValues Γ C o V : Set (Space Γ C)) := by
  classical
  apply subset_antisymm (image_preimage_subset _ _)
  intro p hp
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, rfl⟩

omit [DiscreteTopology Γ] in
lemma liftedVertexSet_fiber_invariant (V : Finset (fundamentalDomain Γ C o))
    (z w : fundamentalDomain Γ C o)
    (he : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) :
    z ∈ liftedVertexSet Γ C o V ↔ w ∈ liftedVertexSet Γ C o V := by
  change fundamentalProjection Γ C o z ∈ vertexValues Γ C o V ↔
    fundamentalProjection Γ C o w ∈ vertexValues Γ C o V
  rw [he]

omit [DiscreteTopology Γ] in
lemma liftedVertexSet_action_invariant (V : Finset (fundamentalDomain Γ C o))
    (γ : Γ) (z w : fundamentalDomain Γ C o) (hw : γ • z.val = w.val) :
    z ∈ liftedVertexSet Γ C o V ↔ w ∈ liftedVertexSet Γ C o V := by
  apply liftedVertexSet_fiber_invariant Γ C o V z w
  apply Subtype.ext
  change OrbitSurface.projection Γ z = OrbitSurface.projection Γ w
  rw [← hw, OrbitSurface.projection_smul]

variable [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma interior_domain_fiber_invariant (hInv : Invariant Γ C)
    (z w : fundamentalDomain Γ C o)
    (hp : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) :
    z.val ∈ interior C ↔ w.val ∈ interior C := by
  rw [← preimage_interior Γ C hInv]
  change OrbitSurface.projection Γ z ∈ interior (imageDomain Γ C) ↔
    OrbitSurface.projection Γ w ∈ interior (imageDomain Γ C)
  have he : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w := congrArg Subtype.val hp
  rw [he]

lemma nearest_card_fiber_invariant (z w : fundamentalDomain Γ C o)
    (hp : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) :
    (nearestOrbitSites Γ o z).card = (nearestOrbitSites Γ o w).card := by
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp)
  rw [← hγ]
  simpa only [inv_inv] using (nearestOrbitSites_card_inv_smul Γ o z γ⁻¹).symm


/-- Two distinct affine zeros and an off-line actual center give the real planar basis. -/
lemma zero_pair_transverse (f : ℂ →ᴬ[ℝ] ℝ) (c a b : ℂ)
    (hfc : f c ≠ 0) (hfa : f a = 0) (hfb : f b = 0) (hab : a ≠ b) :
    a - c ≠ 0 ∧ ((b - c) / (a - c)).im ≠ 0 := by
  have ha : a - c ≠ 0 := by
    intro he
    exact hfc ((sub_eq_zero.mp he) ▸ hfa)
  refine ⟨ha, ?_⟩
  intro him
  let u := (b - c) / (a - c)
  have hu : u = (u.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact him
  have he : b - c = u.re • (a - c) := by
    have hh : u * (a - c) = b - c := div_mul_cancel₀ _ ha
    rw [hu] at hh
    exact hh.symm
  have hh := congrArg f.contLinear he
  rw [map_smul] at hh
  have ha' := f.contLinear_map_vsub a c
  have hb' := f.contLinear_map_vsub b c
  change f.contLinear (a - c) = f a - f c at ha'
  change f.contLinear (b - c) = f b - f c at hb'
  rw [ha', hb', hfa, hfb] at hh
  change 0 - f c = u.re * (0 - f c) at hh
  have hr : u.re = 1 := by
    have hmul : (u.re - 1) * f c = 0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfc)
  rw [hr, one_smul] at he
  exact hab (sub_left_injective he).symm

omit [DiscreteTopology Γ] in
/-- On any genuine nondegenerate actual face, every nonunit tied site is the same label.
Only K⊆D and actual affine endpoints are used; full-D finite-sidedness/area are absent. -/
theorem true_face_nonunit_ties_unique {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e : TrueFace f) (z : ℍ) (hz : klein z ∈ faceOpen f hcompact e)
    (γ δ : Γ) (hγ : γ ≠ 1) (hδ : δ ≠ 1)
    (htγ : dist z o = dist z (γ • o)) (htδ : dist z o = dist z (δ • o)) : γ = δ := by
  let a := faceStart f hcompact e
  let b := faceFinish f hcompact e
  have hend := face_endpoints_spec f hcompact e
  have hle (η : Γ) (w : ℂ) (hw : w ∈ affineRegion f) :
      kleinDistanceForm o (η • o) w ≤ 0 := by
    rw [← hmodel] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact (dist_le_iff_klein_halfplane o (η • o) v).mp (hv.1 η)
  have hγends := distanceForm_zero_endpoints_of_openSegment o (γ • o) a b (klein z) hz
    (hle γ a hend.2.1.1) (hle γ b hend.2.2.1.1)
    ((dist_eq_iff_kleinDistanceForm_zero o _ z).mp htγ)
  have hδends := distanceForm_zero_endpoints_of_openSegment o (δ • o) a b (klein z) hz
    (hle δ a hend.2.1.1) (hle δ b hend.2.2.1.1)
    ((dist_eq_iff_kleinDistanceForm_zero o _ z).mp htδ)
  have hn (η : Γ) (hη : η ≠ 1) : kleinDistanceForm o (η • o) (klein o) ≠ 0 := by
    intro he
    have hd := (dist_eq_iff_kleinDistanceForm_zero o (η • o) o).mpr he
    apply hη
    apply IsCancelSMul.eq_one_of_smul (x := o)
    apply dist_eq_zero.mp
    simpa only [dist_self, dist_comm] using hd.symm
  have htrans := zero_pair_transverse (kleinComparisonAffine o (γ • o)) (klein o) a b
    (hn γ hγ) hγends.1 hγends.2 hend.1
  obtain ⟨t, ht, he⟩ := affine_zero_pair_proportional
    (kleinComparisonAffine o (γ • o)) (kleinComparisonAffine o (δ • o))
    (klein o) a b htrans.1 htrans.2 hγends.1 hγends.2 hδends.1 hδends.2 (hn γ hγ) (hn δ hδ)
  have hqo : γ • o ≠ o := fun hh => hγ (IsCancelSMul.eq_one_of_smul hh)
  exact IsCancelSMul.right_cancel γ δ o
    (kleinDistanceForm_site_rigidity o (γ • o) (δ • o) t ht hqo he)

omit [DiscreteTopology Γ] in
/-- Complete actual qK fibers on an open face with its actual nonunit tied element. -/
theorem true_face_projection_fiber {ι : Type*} [Fintype ι]
    (hInv : Invariant Γ C) (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e : TrueFace f) (z w : fundamentalDomain Γ C o) (hz : klein z ∈ faceOpen f hcompact e)
    (γ : Γ) (hγ : γ ≠ 1) (htie : dist z.val o = dist z.val (γ • o)) :
    fundamentalProjection Γ C o z = fundamentalProjection Γ C o w ↔
      w.val = z.val ∨ w.val = γ⁻¹ • z.val := by
  constructor
  · intro hp
    obtain ⟨η, hη, hw⟩ := (fundamental_projection_fiber_contact Γ C o hInv z w).mp hp
    by_cases hunit : η = 1
    · exact Or.inl (by simpa only [hunit, inv_one, one_smul] using hw)
    · have heq := true_face_nonunit_ties_unique Γ C o f hcompact hmodel e z hz η γ
        hunit hγ hη.2.2 htie
      exact Or.inr (heq ▸ hw)
  · rintro (he | he)
    · exact Subtype.ext (congrArg (OrbitSurface.projection Γ) he.symm)
    · apply Subtype.ext
      change OrbitSurface.projection Γ z = OrbitSurface.projection Γ w
      rw [he, OrbitSurface.projection_smul]



omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A deck element carrying one interior point of a true face into K carries the whole
closed face into K. The original metric contact supplies this, including both endpoints. -/
theorem true_face_translate_mem {ι : Type*} [Fintype ι]
    (hInv : Invariant Γ C) (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e : TrueFace f) (z : ℍ) (hz : klein z ∈ faceOpen f hcompact e)
    (γ : Γ) (hγz : γ • z ∈ fundamentalDomain Γ C o) :
    ∀ x : ℍ, klein x ∈ e.val → γ • x ∈ fundamentalDomain Γ C o := by
  have hzK : z ∈ fundamentalDomain Γ C o := by
    have hh := face_isExtreme f e |>.1 (faceOpen_subset f hcompact e hz)
    rw [← hmodel] at hh
    exact (klein_injective.mem_set_image).mp hh
  have hzContact : z ∈ restrictedContact Γ C o γ⁻¹ := by
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨hzK, mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hγz)⟩
  have hend := face_endpoints_spec f hcompact e
  have hle (w : ℂ) (hw : w ∈ affineRegion f) :
      kleinDistanceForm o (γ⁻¹ • o) w ≤ 0 := by
    rw [← hmodel] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact (dist_le_iff_klein_halfplane o _ v).mp (hv.1 γ⁻¹)
  have hzero := distanceForm_zero_endpoints_of_openSegment o (γ⁻¹ • o)
    (faceStart f hcompact e) (faceFinish f hcompact e) (klein z) hz
    (hle _ hend.2.1.1) (hle _ hend.2.2.1.1)
    ((dist_eq_iff_kleinDistanceForm_zero o _ z).mp hzContact.2.2)
  intro x hx
  have hxK : x ∈ fundamentalDomain Γ C o := by
    have hh := face_isExtreme f e |>.1 hx
    rw [← hmodel] at hh
    exact (klein_injective.mem_set_image).mp hh
  have hx0 : kleinDistanceForm o (γ⁻¹ • o) (klein x) = 0 := by
    rw [hend.2.2.2] at hx
    obtain ⟨a, b, ha, hb, hab, he⟩ := hx
    rw [← he, kleinDistanceForm_combo _ _ _ _ _ _ hab, hzero.1, hzero.2]
    simp
  have hxContact : x ∈ restrictedContact Γ C o γ⁻¹ :=
    ⟨hxK.2, hxK.1, (dist_eq_iff_kleinDistanceForm_zero o _ x).mpr hx0⟩
  rw [restrictedContact_eq_overlap Γ C o hInv] at hxContact
  simpa using (mem_smul_set_iff_inv_smul_mem.mp hxContact.2)

omit [DiscreteTopology Γ] in
/-- The genuine extreme vertices are invariant under the complete actual qK fibers.
This uses open-chord preservation and extremality, not a nearest-site threshold premise. -/
theorem true_vertices_fiber_invariant {ι : Type*} [Finite ι]
    (hInv : Invariant Γ C) (hc : IsClosed C)
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (z w : fundamentalDomain Γ C o)
    (hp : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) :
    klein z ∈ (affineRegion f).extremePoints ℝ ↔
      klein w ∈ (affineRegion f).extremePoints ℝ := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ z w : fundamentalDomain Γ C o,
      fundamentalProjection Γ C o z = fundamentalProjection Γ C o w →
      klein z ∈ (affineRegion f).extremePoints ℝ →
      klein w ∈ (affineRegion f).extremePoints ℝ from
    ⟨h z w hp, h w z hp.symm⟩
  intro z w hp hz
  have hzF : z.val ∈ frontier (fundamentalDomain Γ C o) := by
    rw [← preimage_frontier_klein_image, hmodel]
    exact ⟨subset_closure (extremePoints_subset hz), fun hi =>
      (disjoint_interior_extremePoints (affineRegion f)).le_bot ⟨hi, hz⟩⟩
  have hwF : w.val ∈ frontier (fundamentalDomain Γ C o) := by
    rw [(fundamentalDomain_closed Γ C o hc).frontier_eq]
    refine ⟨w.property, ?_⟩
    intro hwI
    exact (fundamental_interior_frontier_disjoint Γ C o hc).le_bot
      ⟨⟨w, hwI, rfl⟩, z, hzF, congrArg Subtype.val hp⟩
  have hwF' : klein w ∈ frontier (affineRegion f) := by
    rw [← hmodel]
    change w.val ∈ klein ⁻¹' frontier (klein '' fundamentalDomain Γ C o)
    rwa [preimage_frontier_klein_image]
  rw [true_faces_frontier_cover f hcompact] at hwF'
  rcases hwF' with hw | hw
  · exact hw
  obtain ⟨e, he⟩ := mem_iUnion.mp hw
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp
    (congrArg Subtype.val hp.symm)
  have hmap := true_face_translate_mem Γ C o hInv f hcompact hmodel e w he γ
    (by simpa only [hγ] using z.property)
  have hend := face_endpoints_spec f hcompact e
  have pull (x : ℂ) (hx : x ∈ affineRegion f) :
      ∃ v : ℍ, v ∈ fundamentalDomain Γ C o ∧ klein v = x := by
    rw [← hmodel] at hx
    exact hx
  obtain ⟨a, ha, hka⟩ := pull _ hend.2.1.1
  obtain ⟨b, hb, hkb⟩ := pull _ hend.2.2.1.1
  have haF : klein a ∈ e.val := by rw [hka, hend.2.2.2]; exact left_mem_segment ℝ _ _
  have hbF : klein b ∈ e.val := by rw [hkb, hend.2.2.2]; exact right_mem_segment ℝ _ _
  have hab : a ≠ b := fun heq => hend.1 (hka.symm.trans ((congrArg klein heq).trans hkb))
  have hseg : klein (γ • w.val) ∈ openSegment ℝ (klein (γ • a)) (klein (γ • b)) := by
    have hh := kleinAction_mem_openSegment
      (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein a) (klein b) (klein w)
      (klein_norm_lt_one a).le (klein_norm_lt_one b).le
      (fun hh => hab (klein_injective hh)) (by
        simpa only [hka, hkb, faceOpen] using he)
    change klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • w.val) ∈
      openSegment ℝ (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • a))
        (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • b))
    simpa only [kleinAction_klein] using hh
  have haS : klein (γ • a) ∈ affineRegion f := by rw [← hmodel]; exact ⟨_, hmap a haF, rfl⟩
  have hbS : klein (γ • b) ∈ affineRegion f := by rw [← hmodel]; exact ⟨_, hmap b hbF, rfl⟩
  have hne : klein (γ • a) ≠ klein (γ • b) :=
    fun hh => hab ((MulAction.injective γ) (klein_injective hh))
  have hd := openSegment_disjoint_extremes (affineRegion f) haS hbS hne
  rw [hγ] at hseg
  exact False.elim (hd.le_bot ⟨hseg, hz⟩)



omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original deck action preserves the actual open Klein chord, with its actual
transformed endpoints; its interval parameter is not assumed affine. -/
lemma action_open_chord (γ : Γ) (a b z : ℍ) (hab : a ≠ b)
    (hz : klein z ∈ openSegment ℝ (klein a) (klein b)) :
    klein (γ • z) ∈ openSegment ℝ (klein (γ • a)) (klein (γ • b)) := by
  have hh := kleinAction_mem_openSegment
    (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein a) (klein b) (klein z)
    (klein_norm_lt_one a).le (klein_norm_lt_one b).le
    (fun he => hab (klein_injective he)) hz
  change klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • z) ∈
    openSegment ℝ (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • a))
      (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • b))
  simpa only [kleinAction_klein] using hh

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma action_closed_chord (γ : Γ) (a b z : ℍ)
    (hz : klein z ∈ segment ℝ (klein a) (klein b)) :
    klein (γ • z) ∈ segment ℝ (klein (γ • a)) (klein (γ • b)) := by
  have hh : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein z) ∈
      segment ℝ (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein a))
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein b)) := by
    rw [← kleinAction_image_segment_closed _ _ _
      (klein_norm_lt_one a).le (klein_norm_lt_one b).le]
    exact ⟨klein z, hz, rfl⟩
  change klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • z) ∈
    segment ℝ (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • a))
      (klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • b))
  simpa only [kleinAction_klein] using hh

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- If actual open faces have a shared orbit value, the actual element sends each
point of the whole first closed face into the second closed face. -/
theorem true_face_translate_subset {ι : Type*} [Fintype ι]
    (hInv : Invariant Γ C) (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e d : TrueFace f) (z : ℍ) (hz : klein z ∈ faceOpen f hcompact e)
    (γ : Γ) (hw : klein (γ • z) ∈ faceOpen f hcompact d) :
    ∀ x : ℍ, klein x ∈ e.val → klein (γ • x) ∈ d.val := by
  have hwK : γ • z ∈ fundamentalDomain Γ C o := by
    have hh := (face_isExtreme f d).1 (faceOpen_subset f hcompact d hw)
    rw [← hmodel] at hh
    exact klein_injective.mem_set_image.mp hh
  have hmap := true_face_translate_mem Γ C o hInv f hcompact hmodel e z hz γ hwK
  have he := face_endpoints_spec f hcompact e
  obtain ⟨a, ha, hka⟩ := (hmodel ▸ he.2.1.1 :
    faceStart f hcompact e ∈ klein '' fundamentalDomain Γ C o)
  obtain ⟨b, hb, hkb⟩ := (hmodel ▸ he.2.2.1.1 :
    faceFinish f hcompact e ∈ klein '' fundamentalDomain Γ C o)
  have haF : klein a ∈ e.val := by rw [hka, he.2.2.2]; exact left_mem_segment ℝ _ _
  have hbF : klein b ∈ e.val := by rw [hkb, he.2.2.2]; exact right_mem_segment ℝ _ _
  have haS : klein (γ • a) ∈ affineRegion f := by rw [← hmodel]; exact ⟨_, hmap a haF, rfl⟩
  have hbS : klein (γ • b) ∈ affineRegion f := by rw [← hmodel]; exact ⟨_, hmap b hbF, rfl⟩
  have hab : a ≠ b := fun hh => he.1 (hka.symm.trans ((congrArg klein hh).trans hkb))
  have hseg := action_open_chord Γ γ a b z hab (by simpa only [hka, hkb, faceOpen] using hz)
  have haD := (face_isExtreme f d).left_mem_of_mem_openSegment haS hbS
    (faceOpen_subset f hcompact d hw) hseg
  have hbD := (face_isExtreme f d).right_mem_of_mem_openSegment haS hbS
    (faceOpen_subset f hcompact d hw) hseg
  intro x hx
  apply (face_convex f d).segment_subset haD hbD
  apply action_closed_chord Γ γ a b x
  simpa only [hka, hkb, he.2.2.2] using hx

omit [DiscreteTopology Γ] in
/-- The actual quotient is injective on each true open face. No arbitrary seam
reversal formula is introduced, and endpoint loops remain possible after projection. -/
theorem true_open_face_projection_injective {ι : Type*} [Fintype ι]
    (hInv : Invariant Γ C) (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e : TrueFace f) (z w : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hw : klein w ∈ faceOpen f hcompact e)
    (hp : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w) : z = w := by
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (congrArg Subtype.val hp)
  by_cases hunit : γ = 1
  · exact Subtype.ext (by simpa only [hunit, one_smul] using hγ)
  have hmap := true_face_translate_mem Γ C o hInv f hcompact hmodel e z hz γ
    (by simpa only [hγ] using w.property)
  have hwContact : w.val ∈ restrictedContact Γ C o γ⁻¹ := by
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨w.property, mem_smul_set_iff_inv_smul_mem.mpr (by simpa using
      (hmap w (faceOpen_subset f hcompact e hw)))⟩
  have hwContact' : w.val ∈ restrictedContact Γ C o γ := by
    rw [restrictedContact_eq_overlap Γ C o hInv]
    exact ⟨w.property, ⟨z.val, z.property, hγ⟩⟩
  have hself := true_face_nonunit_ties_unique Γ C o f hcompact hmodel e w hw γ γ⁻¹
    hunit (inv_ne_one.mpr hunit) hwContact'.2.2 hwContact.2.2
  exact False.elim (hunit (actual_self_inverse_eq_one Γ γ hself))

end WP.Geometry.HyperbolicModel.ConvexDomain
