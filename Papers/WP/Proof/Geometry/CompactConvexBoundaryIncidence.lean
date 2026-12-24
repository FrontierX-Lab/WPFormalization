import Papers.WP.Proof.Geometry.CompactConvexPhysicalBoundaryAngles

set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric InnerProductGeometry

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans Axial

lemma affine_zero_endpoints_of_openSegment (g : ℂ →ᴬ[ℝ] ℝ) (a b z : ℂ)
    (hz : z ∈ openSegment ℝ a b) (ha : g a ≤ 0) (hb : g b ≤ 0) (hzero : g z = 0) :
    g a = 0 ∧ g b = 0 := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := hz
  have hh := Convex.combo_affine_apply (f := g.toAffineMap) (x := a) (y := b) hst
  change g (s • a + t • b) = s * g a + t * g b at hh
  rw [he, hzero] at hh
  have hsa : 0 ≤ s * g a := by
    have htb := mul_nonpos_of_nonneg_of_nonpos ht.le hb
    linarith
  have htb : 0 ≤ t * g b := by
    have hsa' := mul_nonpos_of_nonneg_of_nonpos hs.le ha
    linarith
  exact ⟨le_antisymm ha ((mul_nonneg_iff_of_pos_left hs).mp hsa),
    le_antisymm hb ((mul_nonneg_iff_of_pos_left ht).mp htb)⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

include hconv ho hgeo hmodel in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A true face meeting the physical frontier in its interior lies on one actual
complete boundary line, including both original endpoints. -/
lemma true_face_physical_line (e : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z ∈ frontier C) :
    ∃ P : SL(2, ℝ), range (conjugateAxis P) ⊆ frontier C ∧
      ∀ x : ℍ, klein x ∈ e.val → x ∈ range (conjugateAxis P) := by
  obtain ⟨P, hzP, hP⟩ := normalized_complete_boundary C hgeo z hzb
  let L := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hsupport := (boundaryAffine_domain_support C o hconv ho P hP).2
  have hle (x : ℂ) (hx : x ∈ affineRegion f) : L x ≤ 0 := by
    rw [← hmodel] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hsupport _ ⟨w, hw.2, rfl⟩
  have hzero : L (klein z) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P z).mpr hzP)
  have he := face_endpoints_spec f hcompact e
  have hzends := affine_zero_endpoints_of_openSegment L _ _ _ hz
    (hle _ he.2.1.1) (hle _ he.2.2.1.1) hzero
  refine ⟨P, hP, ?_⟩
  intro x hx
  apply (boundaryAxisAffine_zero_iff P x).mp
  apply (centerOrientedAffine_zero (boundaryAxisAffine P) (klein o) (klein x)).mp
  rw [he.2.2.2] at hx
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hx
  have hh := Convex.combo_affine_apply (f := L.toAffineMap)
    (x := faceStart f hcompact e) (y := faceFinish f hcompact e) hst
  change L (s • faceStart f hcompact e + t • faceFinish f hcompact e) =
    s * L (faceStart f hcompact e) + t * L (faceFinish f hcompact e) at hh
  rw [hsum, hzends.1, hzends.2, mul_zero, mul_zero, add_zero] at hh
  exact hh

include hInv hconv ho hgeo hmodel in
omit [DiscreteTopology Γ] in
/-- Physical open faces have no nonidentity Dirichlet tie. The other actual site
would lie on the forbidden side of the genuine supporting boundary line. -/
theorem true_physical_face_no_nonunit_tie (e : TrueFace f) (z : ℍ)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z ∈ frontier C)
    (γ : Γ) (hγ : γ ≠ 1) : dist z o ≠ dist z (γ • o) := by
  intro htie
  obtain ⟨P, hP, hline⟩ := true_face_physical_line Γ C o hconv ho hgeo f hcompact hmodel e z hz hzb
  let L := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  let A := kleinComparisonAffine o (γ • o)
  let a := faceStart f hcompact e
  let b := faceFinish f hcompact e
  have hend := face_endpoints_spec f hcompact e
  have hsite : γ • o ≠ o := fun he => hγ (IsCancelSMul.eq_one_of_smul he)
  have hAc : A (klein o) < 0 := by
    have hpos := kleinDistanceForm_at_site_pos (γ • o) o (Ne.symm hsite)
    rw [kleinDistanceForm_swap] at hpos
    exact neg_pos.mp hpos
  have hle (w : ℂ) (hw : w ∈ affineRegion f) : A w ≤ 0 := by
    rw [← hmodel] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact (dist_le_iff_klein_halfplane o (γ • o) v).mp (hv.1 γ)
  have hAzero := distanceForm_zero_endpoints_of_openSegment o (γ • o) a b (klein z) hz
    (hle _ hend.2.1.1) (hle _ hend.2.2.1.1)
    ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) z).mp htie)
  have hLzero (x : ℂ) (hx : x ∈ e.val) : L x = 0 := by
    have hS := (face_isExtreme f e).1 hx
    rw [← hmodel] at hS
    obtain ⟨w, _, he⟩ := hS
    rw [← he]
    exact (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P w).mpr (hline w (he ▸ hx)))
  have hLa : L a = 0 := hLzero a (hend.2.2.2.symm ▸ left_mem_segment ℝ a b)
  have hLb : L b = 0 := hLzero b (hend.2.2.2.symm ▸ right_mem_segment ℝ a b)
  have hLc : L (klein o) < 0 := (boundaryAffine_domain_support C o hconv ho P hP).1
  have htrans := zero_pair_transverse A (klein o) a b hAc.ne hAzero.1 hAzero.2 hend.1
  obtain ⟨t, _, he⟩ := affine_zero_pair_proportional L A (klein o) a b
    htrans.1 htrans.2 hLa hLb hAzero.1 hAzero.2 hLc.ne hAc.ne
  have ht : 0 < t := by
    have hh := he (klein o)
    by_contra! hn
    have hp := mul_nonneg_of_nonpos_of_nonpos hn hAc.le
    rw [← hh] at hp
    exact hLc.not_ge hp
  have hforbidden : L (klein (γ • o)) ≤ 0 :=
    (boundaryAffine_domain_support C o hconv ho P hP).2 _
      ⟨γ • o, hInv γ o (interior_subset ho), rfl⟩
  rw [he] at hforbidden
  exact (mul_pos ht (kleinDistanceForm_at_site_pos o (γ • o) hsite)).not_ge hforbidden

include hInv hconv ho hgeo hmodel in
omit [DiscreteTopology Γ] in
/-- Exact singleton original qK fiber at a physical open face. -/
theorem true_physical_open_face_fiber (e : TrueFace f) (z w : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∈ frontier C) :
    fundamentalProjection Γ C o z = fundamentalProjection Γ C o w ↔ w = z := by
  constructor
  · intro hp
    obtain ⟨γ, hγ, hw⟩ := (fundamental_projection_fiber_contact Γ C o hInv z w).mp hp
    have hunit : γ = 1 := by
      by_contra hn
      exact true_physical_face_no_nonunit_tie Γ C o hInv hconv ho hgeo f hcompact hmodel
        e z.val hz hzb γ hn hγ.2.2
    apply Subtype.ext
    simpa only [hunit, inv_one, one_smul] using hw
  · rintro rfl
    rfl

include hmodel in
/-- A nonphysical open true face has an actual second tied original site. -/
lemma true_open_face_seam_site (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∉ frontier C) :
    ∃ γ : Γ, γ ≠ 1 ∧ dist z.val o = dist z.val (γ • o) := by
  have hzI : z.val ∈ interior C := by
    by_contra hn
    exact hzb ((mem_frontier_iff_notMem_interior z.property.2).mpr hn)
  have hzF : z.val ∈ frontier (fundamentalDomain Γ C o) := by
    rw [← preimage_frontier_klein_image, hmodel]
    exact face_subset_frontier f e (faceOpen_subset f hcompact e hz)
  have hzDF : z.val ∈ frontier (dirichletCell Γ o) := by
    apply (mem_frontier_iff_notMem_interior z.property.1).mpr
    intro hzDI
    exact (mem_frontier_iff_notMem_interior z.property).mp hzF
      (by
        change z.val ∈ interior (dirichletCell Γ o ∩ C)
        rw [interior_inter]
        exact ⟨hzDI, hzI⟩)
  rw [frontier_dirichletCell_eq] at hzDF
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp hzDF.2
  exact ⟨γ.val, γ.property, hγ⟩

lemma face_mem_open_of_not_extreme (e : TrueFace f) (x : ℂ) (hx : x ∈ e.val)
    (hne : x ∉ (affineRegion f).extremePoints ℝ) : x ∈ faceOpen f hcompact e := by
  have he := face_endpoints_spec f hcompact e
  rw [he.2.2.2] at hx
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hx
  have hs0 : s ≠ 0 := by
    intro hz
    have ht1 : t = 1 := by linarith
    rw [hz, ht1, zero_smul, one_smul, zero_add] at hsum
    exact hne (hsum ▸ he.2.2.1)
  have ht0 : t ≠ 0 := by
    intro hz
    have hs1 : s = 1 := by linarith
    rw [hz, hs1, zero_smul, one_smul, add_zero] at hsum
    exact hne (hsum ▸ he.2.1)
  exact ⟨s, t, hs.lt_of_ne (Ne.symm hs0), ht.lt_of_ne (Ne.symm ht0), hst, hsum⟩

include hInv hc hmodel in
omit [DiscreteTopology Γ] in
lemma open_face_fiber_not_extreme (e : TrueFace f) (z w : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e)
    (hp : fundamentalProjection Γ C o w = fundamentalProjection Γ C o z) :
    klein w ∉ (affineRegion f).extremePoints ℝ := by
  intro hw
  have hext := (true_vertices_fiber_invariant Γ C o hInv hc f hcompact hmodel w z hp).mp hw
  exact (faceOpen_avoids_extremes f hcompact e).le_bot ⟨hz, hext⟩

include hInv hc hmodel in
omit [DiscreteTopology Γ] in
/-- Each actual qK fiber point of an open face belongs to one unique true open face. -/
lemma open_face_fiber_unique_true_face (e : TrueFace f) (z w : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e)
    (hp : fundamentalProjection Γ C o w = fundamentalProjection Γ C o z) :
    ∃! d : TrueFace f, klein w ∈ faceOpen f hcompact d := by
  have hzF : z.val ∈ frontier (fundamentalDomain Γ C o) := by
    rw [← preimage_frontier_klein_image, hmodel]
    exact face_subset_frontier f e (faceOpen_subset f hcompact e hz)
  have hwF : w.val ∈ frontier (fundamentalDomain Γ C o) := by
    apply (mem_frontier_iff_notMem_interior w.property).mpr
    intro hwI
    exact (fundamental_interior_frontier_disjoint Γ C o hc).le_bot
      ⟨⟨w, hwI, rfl⟩, z, hzF, congrArg Subtype.val hp.symm⟩
  have hwF' : klein w ∈ frontier (affineRegion f) := by
    rw [← hmodel]
    change w.val ∈ klein ⁻¹' frontier (klein '' fundamentalDomain Γ C o)
    rwa [preimage_frontier_klein_image]
  rw [true_faces_frontier_cover f hcompact] at hwF'
  rcases hwF' with hext | hedge
  · exact (open_face_fiber_not_extreme Γ C o hInv hc f hcompact hmodel e z w hz hp hext).elim
  · obtain ⟨d, hd⟩ := mem_iUnion.mp hedge
    refine ⟨d, hd, ?_⟩
    intro a ha
    by_contra hne
    exact (faceOpen_disjoint f hcompact a d hne).le_bot ⟨ha, hd⟩

include hInv hc hmodel in
omit [DiscreteTopology Γ] in
lemma projected_face_unique_preimage (e d : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e)
    (hd : projectedFace Γ C o f d = projectedFace Γ C o f e) :
    ∃! w : fundamentalDomain Γ C o,
      fundamentalProjection Γ C o w = fundamentalProjection Γ C o z ∧
        klein w ∈ faceOpen f hcompact d := by
  have hm : fundamentalProjection Γ C o z ∈ projectedFace Γ C o f d := by
    rw [hd]
    exact ⟨z, faceOpen_subset f hcompact e hz, rfl⟩
  obtain ⟨w, hw, hp⟩ := hm
  have hwO := face_mem_open_of_not_extreme f hcompact d (klein w) hw
    (open_face_fiber_not_extreme Γ C o hInv hc f hcompact hmodel e z w hz hp)
  refine ⟨w, ⟨hp, hwO⟩, ?_⟩
  intro a ha
  exact true_open_face_projection_injective Γ C o hInv f hcompact hmodel d a w
    ha.2 hwO (ha.1.trans hp.symm)

/-- Original closed projected-face fibers and actual point fibers are genuinely equivalent.
The chosen point is uniquely fixed by its original qK value and true open face. -/
def projectedFacePointFiberEquiv (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) :
    {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} ≃
      {w : fundamentalDomain Γ C o //
        fundamentalProjection Γ C o w = fundamentalProjection Γ C o z} := by
  let point := fun d : {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} =>
    (projected_face_unique_preimage Γ C o hInv hc f hcompact hmodel e d.val z hz d.property).choose
  have spec (d : {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e}) :
      fundamentalProjection Γ C o (point d) = fundamentalProjection Γ C o z ∧
        klein (point d) ∈ faceOpen f hcompact d.val :=
    (projected_face_unique_preimage Γ C o hInv hc f hcompact hmodel e d.val z hz d.property)
      |>.choose_spec.1
  apply Equiv.ofBijective (fun d => ⟨point d, (spec d).1⟩)
  constructor
  · intro d a he
    apply Subtype.ext
    have hh : point d = point a := congrArg Subtype.val he
    by_contra hne
    have hd := (spec d).2
    rw [hh] at hd
    exact (faceOpen_disjoint f hcompact d.val a.val hne).le_bot ⟨hd, (spec a).2⟩
  · intro w
    obtain ⟨d, hd, _⟩ := open_face_fiber_unique_true_face Γ C o hInv hc f hcompact hmodel
      e z w.val hz w.property
    have hde : projectedFace Γ C o f d = projectedFace Γ C o f e :=
      projectedFace_eq_of_open_value Γ C o f hcompact hmodel hInv d e w.val z hd hz w.property
    let a : {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} := ⟨d, hde⟩
    refine ⟨a, Subtype.ext ?_⟩
    exact true_open_face_projection_injective Γ C o hInv f hcompact hmodel d
      (point a) w.val (spec a).2 hd ((spec a).1.trans w.property.symm)

include hInv hc hconv ho hgeo hcompact hmodel in
omit [DiscreteTopology Γ] in
/-- Exactly one actual upstairs face lies over a physical projected open edge. -/
theorem physical_projected_face_fiber_card (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∈ frontier C) :
    Nat.card {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} = 1 := by
  rw [Nat.card_congr (projectedFacePointFiberEquiv Γ C o hInv hc f hcompact hmodel e z hz)]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨z, rfl⟩, ?_⟩
  intro w
  apply Subtype.ext
  exact (true_physical_open_face_fiber Γ C o hInv hconv ho hgeo f hcompact hmodel
    e z w.val hz hzb).mp w.property.symm

include hInv hc hmodel in
/-- Exactly two actual upstairs faces lie over every seam projected open edge.
The second point/face exists, and freeness excludes a self-pair. -/
theorem seam_projected_face_fiber_card (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∉ frontier C) :
    Nat.card {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} = 2 := by
  obtain ⟨γ, hγ, htie⟩ := true_open_face_seam_site Γ C o f hcompact hmodel e z hz hzb
  have hcontact : z.val ∈ restrictedContact Γ C o γ := ⟨z.property.2, z.property.1, htie⟩
  rw [restrictedContact_eq_overlap Γ C o hInv] at hcontact
  let w : fundamentalDomain Γ C o :=
    ⟨γ⁻¹ • z.val, mem_smul_set_iff_inv_smul_mem.mp hcontact.2⟩
  have hp : fundamentalProjection Γ C o w = fundamentalProjection Γ C o z := by
    apply Subtype.ext
    exact OrbitSurface.projection_smul Γ γ⁻¹ z.val
  have hwz : w ≠ z := by
    intro he
    have hh : γ⁻¹ • z.val = z.val := congrArg Subtype.val he
    have hunit : γ⁻¹ = 1 := IsCancelSMul.eq_one_of_smul hh
    exact hγ (inv_eq_one.mp hunit)
  have hcard : Nat.card {v : fundamentalDomain Γ C o //
      fundamentalProjection Γ C o v = fundamentalProjection Γ C o z} = 2 := by
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⟨z, rfl⟩, ⟨w, hp⟩, (fun he => hwz (congrArg Subtype.val he).symm), ?_⟩
    apply Set.eq_univ_of_forall
    intro v
    have hv := (true_face_projection_fiber Γ C o hInv f hcompact hmodel e z v.val hz
      γ hγ htie).mp v.property.symm
    rcases hv with hv | hv
    · exact Or.inl (Subtype.ext (Subtype.ext hv))
    · exact Or.inr (Subtype.ext (Subtype.ext hv))
  rw [Nat.card_congr (projectedFacePointFiberEquiv Γ C o hInv hc f hcompact hmodel e z hz)]
  exact hcard

/-- These are actual equivalences, obtained from the proved exact face fibers. -/
def physicalProjectedFaceFiberEquiv (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∈ frontier C) :
    {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} ≃ Fin 1 :=
  let h := physical_projected_face_fiber_card Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel e z hz hzb
  (Nat.equivFinOfCardPos (by rw [h]; decide)).trans (finCongr h)

/-- The seam second face is a genuinely distinct original face, even for endpoint loops. -/
def seamProjectedFaceFiberEquiv (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) (hzb : z.val ∉ frontier C) :
    {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} ≃ Fin 2 :=
  let h := seam_projected_face_fiber_card Γ C o hInv hc f hcompact hmodel e z hz hzb
  (Nat.equivFinOfCardPos (by rw [h]; decide)).trans (finCongr h)

include hInv hconv ho hgeo hmodel in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Physical means the original projected CLOSED face is contained in the actual
ambient frontier; this distinguishes physical boundary from the seam skeleton. -/
lemma projected_face_physical_iff (e : TrueFace f) (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ faceOpen f hcompact e) :
    projectedFace Γ C o f e ⊆ boundary Γ C ↔ z.val ∈ frontier C := by
  constructor
  · intro h
    have hp := h ⟨z, faceOpen_subset f hcompact e hz, rfl⟩
    change OrbitSurface.projection Γ z ∈ frontier (imageDomain Γ C) at hp
    change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hp
    rwa [preimage_frontier Γ C hInv] at hp
  · intro hzB
    obtain ⟨P, hP, hline⟩ := true_face_physical_line Γ C o hconv ho hgeo
      f hcompact hmodel e z.val hz hzB
    rintro x ⟨w, hw, rfl⟩
    change w.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C hInv]
    exact hP (hline w.val hw)

/-- The index is the actual projected closed face subset, not a paired-edge model. -/
def trueFaceProjectionIndex (e : TrueFace f) : ProjectedFace Γ C o f :=
  ⟨projectedFace Γ C o f e, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩

include hInv hc hconv ho hgeo hcompact hmodel in
lemma projected_face_fiber_exact_card (j : ProjectedFace Γ C o f) :
    Nat.card {d : TrueFace f // trueFaceProjectionIndex Γ C o f d = j} =
      if j.val ⊆ boundary Γ C then 1 else 2 := by
  classical
  let e := projectedFaceRep Γ C o f j
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let z := nativeFaceArc Γ C o f hcompact hmodel e t
  have hz : klein z ∈ faceOpen f hcompact e := nativeFaceArc_open Γ C o f hcompact hmodel e t
    (by constructor <;> norm_num [t])
  have hj : projectedFace Γ C o f e = j.val := projectedFaceRep_spec Γ C o f j
  have hequiv : {d : TrueFace f // trueFaceProjectionIndex Γ C o f d = j} ≃
      {d : TrueFace f // projectedFace Γ C o f d = projectedFace Γ C o f e} :=
    Equiv.subtypeEquivRight fun d => by
      constructor
      · intro h
        exact (congrArg Subtype.val h).trans hj.symm
      · intro h
        apply Subtype.ext
        exact h.trans hj
  rw [Nat.card_congr hequiv]
  by_cases hp : j.val ⊆ boundary Γ C
  · rw [ite_eq_left hp]
    exact physical_projected_face_fiber_card Γ C o hInv hc hconv ho hgeo f hcompact hmodel
      e z hz ((projected_face_physical_iff Γ C o hInv hconv ho hgeo f hcompact hmodel e z hz).mp
        (hj.symm ▸ hp))
  · rw [ite_eq_right hp]
    apply seam_projected_face_fiber_card Γ C o hInv hc f hcompact hmodel e z hz
    intro hzB
    exact hp (hj ▸ (projected_face_physical_iff Γ C o hInv hconv ho hgeo
      f hcompact hmodel e z hz).mpr hzB)

/-- Actual finite physical/seam subcatalogs, with no assumption about their sizes. -/
def physicalProjectedFaces : Finset (ProjectedFace Γ C o f) := by
  classical
  exact Finset.univ.filter (fun j => j.val ⊆ boundary Γ C)

def seamProjectedFaces : Finset (ProjectedFace Γ C o f) := by
  classical
  exact Finset.univ.filter (fun j => ¬j.val ⊆ boundary Γ C)

include hInv hc hconv ho hgeo hcompact hmodel in
/-- The original upstairs true faces have multiplicity one over physical edges and two
over seam edges. Closed endpoint loops do not alter this actual face-fiber count. -/
theorem true_faces_card_eq_physical_add_twice_seam :
    Nat.card (TrueFace f) = (physicalProjectedFaces Γ C o f).card +
      2 * (seamProjectedFaces Γ C o f).card := by
  classical
  let p := trueFaceProjectionIndex Γ C o f
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv p)
  rw [Nat.card_sigma] at hs
  have hf (j : ProjectedFace Γ C o f) : Nat.card {d // p d = j} =
      if j.val ⊆ boundary Γ C then 1 else 2 :=
    projected_face_fiber_exact_card Γ C o hInv hc hconv ho hgeo f hcompact hmodel j
  simp_rw [hf] at hs
  rw [← hs, Finset.sum_ite]
  simp [physicalProjectedFaces, seamProjectedFaces, mul_comm]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma projected_faces_card_eq_physical_add_seam :
    (projectedFaceSets Γ C o f).card = (physicalProjectedFaces Γ C o f).card +
      (seamProjectedFaces Γ C o f).card := by
  classical
  simpa only [physicalProjectedFaces, seamProjectedFaces, Finset.card_univ,
    Fintype.card_coe] using (Finset.card_filter_add_card_filter_not
      (p := fun j : ProjectedFace Γ C o f => j.val ⊆ boundary Γ C) (s := Finset.univ)).symm

end WP.Geometry.HyperbolicModel.ConvexDomain
