import Papers.WP.Proof.Geometry.CompactConvexPrimitiveGeometry
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial

/-- The actual complete boundary line retains its original normalized frame. -/
theorem normalized_complete_boundary (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C) :
    ∀ z ∈ frontier C, ∃ P : SL(2, ℝ),
      z ∈ range (conjugateAxis P) ∧ range (conjugateAxis P) ⊆ frontier C := by
  intro z hz
  obtain ⟨P, U₀, hU₀, hzU₀, hEq₀⟩ := hgeo z hz
  have hzline : z ∈ range (conjugateAxis P) := ((hEq₀).subset ⟨hzU₀, hz⟩).2
  let a := conjugateAxis P
  let S := a ⁻¹' frontier C
  let T := interior S
  have ha : Continuous a := (isometry_conjugateAxis P).continuous
  have hS : IsClosed S := isClosed_frontier.preimage ha
  have hT : IsClosed T := by
    apply isClosed_of_closure_subset
    intro t ht
    have htf : a t ∈ frontier C := (closure_minimal interior_subset hS) ht
    obtain ⟨Q, U, hU, htU, hEq⟩ := hgeo (a t) htf
    have hV : IsOpen (a ⁻¹' U) := hU.preimage ha
    obtain ⟨s, hsV, hsT⟩ := mem_closure_iff.mp ht (a ⁻¹' U) hV htU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hV) s ⟨hsT, hsV⟩
    let r := s + ε / 2
    have hr : r ∈ T ∩ (a ⁻¹' U) := by
      apply hball
      change |s + ε / 2 - s| < ε
      rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith
    have hsr : s ≠ r := by dsimp only [r]; linarith
    have hsline : a s ∈ range (conjugateAxis Q) :=
      ((hEq).subset ⟨hsV, (show s ∈ S from interior_subset hsT)⟩).2
    have hrline : a r ∈ range (conjugateAxis Q) :=
      ((hEq).subset ⟨hr.2, (show r ∈ S from interior_subset hr.1)⟩).2
    have hline := geodesicLine_subset_of_two_points P Q hsr hsline hrline
    have hsub : a ⁻¹' U ⊆ S := by
      intro u hu
      exact ((hEq).symm.subset ⟨hu, hline (mem_range_self u)⟩).2
    exact interior_maximal hsub hV htU
  have hne : T.Nonempty := by
    obtain ⟨t, ht⟩ := hzline
    have hV : IsOpen (a ⁻¹' U₀) := hU₀.preimage ha
    have hsub : a ⁻¹' U₀ ⊆ S := by
      intro u hu
      exact ((hEq₀).symm.subset ⟨hu, mem_range_self u⟩).2
    refine ⟨t, interior_maximal hsub hV ?_⟩
    change conjugateAxis P t ∈ U₀
    rw [ht]
    exact hzU₀
  have hTall : T = univ := (IsClopen.eq_univ ⟨hT, isOpen_interior⟩ hne)
  refine ⟨P, hzline, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (show t ∈ S from interior_subset (show t ∈ T by rw [hTall]; exact mem_univ t))


lemma geodesicLine_eq_of_subset (P Q : SL(2, ℝ))
    (h : range (conjugateAxis P) ⊆ range (conjugateAxis Q)) :
    range (conjugateAxis P) = range (conjugateAxis Q) := by
  obtain ⟨s, hs⟩ := h (mem_range_self 0)
  obtain ⟨t, ht⟩ := h (mem_range_self 1)
  have hst : s ≠ t := by
    intro he
    have he' : conjugateAxis P 0 = conjugateAxis P 1 := hs.symm.trans (he ▸ ht)
    have := (isometry_conjugateAxis P).injective he'
    norm_num at this
  exact h.antisymm (geodesicLine_subset_of_two_points Q P hst
    (hs ▸ mem_range_self 0) (ht ▸ mem_range_self 1))

/-- Near every point of a complete boundary line, this very line is the whole frontier. -/
lemma boundaryLine_local (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) (s : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ conjugateAxis P s ∈ U ∧
      U ∩ frontier C = U ∩ range (conjugateAxis P) := by
  obtain ⟨Q, U, hU, hsU, hEq⟩ := hgeo _ (hP (mem_range_self s))
  have hV : IsOpen (conjugateAxis P ⁻¹' U) := hU.preimage (isometry_conjugateAxis P).continuous
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV s hsU
  let t := s + ε / 2
  have htU : conjugateAxis P t ∈ U := by
    apply hb
    change |s + ε / 2 - s| < ε
    rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have hst : s ≠ t := by dsimp only [t]; linarith
  have hsub := geodesicLine_subset_of_two_points P Q hst
    ((hEq.subset ⟨hsU, hP (mem_range_self s)⟩).2)
    ((hEq.subset ⟨htU, hP (mem_range_self t)⟩).2)
  exact ⟨U, hU, hsU, (geodesicLine_eq_of_subset P Q hsub) ▸ hEq⟩

lemma boundaryLine_eq_of_meet (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (P Q : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (hQ : range (conjugateAxis Q) ⊆ frontier C)
    (hne : (range (conjugateAxis P) ∩ range (conjugateAxis Q)).Nonempty) :
    range (conjugateAxis P) = range (conjugateAxis Q) := by
  obtain ⟨z, ⟨s, rfl⟩, t, ht⟩ := hne
  obtain ⟨U, hU, hsU, hEq⟩ := boundaryLine_local C hgeo Q hQ t
  have hsU' : conjugateAxis P s ∈ U := ht ▸ hsU
  have hV : IsOpen (conjugateAxis P ⁻¹' U) := hU.preimage (isometry_conjugateAxis P).continuous
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV s hsU'
  let r := s + ε / 2
  have hrU : conjugateAxis P r ∈ U := by
    apply hb
    change |s + ε / 2 - s| < ε
    rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have hsr : s ≠ r := by dsimp only [r]; linarith
  exact geodesicLine_eq_of_subset P Q (geodesicLine_subset_of_two_points P Q hsr
    (hEq.subset ⟨hsU', hP (mem_range_self s)⟩).2
    (hEq.subset ⟨hrU, hP (mem_range_self r)⟩).2)

/-- The genuine full line viewed in the actual upstairs frontier. -/
def boundaryLine (C : Set ℍ) (P : SL(2, ℝ)) : Set (frontier C) :=
  Subtype.val ⁻¹' range (conjugateAxis P)

lemma boundaryLine_isClopen (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsClopen (boundaryLine C P) := by
  constructor
  · exact (isometry_conjugateAxis P).isClosedEmbedding.isClosed_range.preimage
      continuous_subtype_val
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨s, hs⟩
    obtain ⟨U, hU, hsU, hEq⟩ := boundaryLine_local C hgeo P hP s
    have hzU : z.val ∈ U := hs ▸ hsU
    apply Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hzU)
    intro w hw
    exact (hEq.subset ⟨hw, w.property⟩).2

def boundaryLineParam (C : Set ℍ) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (t : ℝ) : frontier C :=
  ⟨conjugateAxis P t, hP (mem_range_self t)⟩

lemma boundaryLineParam_isometry (C : Set ℍ) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) : Isometry (boundaryLineParam C P hP) :=
  fun s t => (isometry_conjugateAxis P).edist_eq s t

lemma range_boundaryLineParam (C : Set ℍ) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    range (boundaryLineParam C P hP) = boundaryLine C P := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self t
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩

lemma boundaryLine_isConnected (C : Set ℍ) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) : IsConnected (boundaryLine C P) := by
  rw [← range_boundaryLineParam C P hP]
  exact isConnected_range (boundaryLineParam_isometry C P hP).continuous

lemma boundaryLine_eq_connectedComponent (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) (z : frontier C)
    (hz : z ∈ boundaryLine C P) : boundaryLine C P = connectedComponent z :=
  ((boundaryLine_isConnected C P hP).subset_connectedComponent hz).antisymm
    ((boundaryLine_isClopen C hgeo P hP).connectedComponent_subset hz)


lemma boundaryLineParam_openEmbedding (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsOpenEmbedding (boundaryLineParam C P hP) := by
  refine ⟨(boundaryLineParam_isometry C P hP).isEmbedding, ?_⟩
  rw [range_boundaryLineParam]
  exact (boundaryLine_isClopen C hgeo P hP).isOpen

/-- Local connectedness is proved on the actual frontier, including the empty frontier. -/
theorem frontier_locallyConnected (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C) :
    LocallyConnectedSpace (frontier C) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro z U hU
  obtain ⟨P, ⟨s, hs⟩, hP⟩ := normalized_complete_boundary C hgeo z z.property
  let f := boundaryLineParam C P hP
  have hf := boundaryLineParam_openEmbedding C hgeo P hP
  have hs : f s = z := Subtype.ext hs
  have hUs : U ∈ nhds (f s) := by rw [hs]; exact hU
  have hW : f ⁻¹' U ∈ nhds s := hf.continuous.continuousAt hUs
  obtain ⟨V, hVsub, hVopen, hsV, hVconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace ℝ)
      s _ hW
  refine ⟨f '' V, ?_, hf.isOpenMap V hVopen, ⟨s, hsV, hs⟩,
    hVconn.image f hf.continuous.continuousOn⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hVsub ht

variable (Γ : Subgroup SL(2, ℝ))

/-- The actual nested boundary subtype and the ambient frontier use the same points. -/
def boundaryAmbientHomeomorph (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) :
    ↥(boundary Γ C) ≃ₜ ↥(frontier (imageDomain Γ C)) where
  toFun z := ⟨z.val.val, z.property⟩
  invFun z := ⟨⟨z.val, (frontier_subset_iff_isClosed.mpr (imageDomain_closed Γ C hInv hc))
    z.property⟩, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Restriction of the genuine orbit projection to the full upstairs frontier. -/
def boundaryProjection (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) :
    frontier C → boundary Γ C :=
  (boundaryAmbientHomeomorph Γ C hInv hc).symm ∘
    (frontier (imageDomain Γ C)).restrictPreimage (OrbitSurface.projection Γ) ∘
      Homeomorph.setCongr (preimage_frontier Γ C hInv).symm

@[simp] lemma boundaryProjection_val (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (z : frontier C) : (boundaryProjection Γ C hInv hc z).val.val =
      OrbitSurface.projection Γ z := rfl

theorem boundaryProjection_openQuotient (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) :
    IsOpenQuotientMap (boundaryProjection Γ C hInv hc) :=
  (boundaryAmbientHomeomorph Γ C hInv hc).symm.isOpenQuotientMap.comp
    (((OrbitSurface.isOpenQuotientMap_projection Γ).restrictPreimage _).comp
      (Homeomorph.setCongr (preimage_frontier Γ C hInv).symm).isOpenQuotientMap)

theorem boundary_locallyConnected (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) : LocallyConnectedSpace (boundary Γ C) := by
  have := frontier_locallyConnected C hgeo
  exact Topology.IsCoinducing.locallyConnectedSpace
    (boundaryProjection_openQuotient Γ C hInv hc).isQuotientMap.isCoinducing

theorem boundary_compact (C : Set ℍ) (hQ : IsCompact (imageDomain Γ C)) :
    CompactSpace (boundary Γ C) := by
  have := isCompact_iff_compactSpace.mp hQ
  exact isCompact_iff_compactSpace.mp
    ((isClosed_frontier.preimage continuous_subtype_val).isCompact)

/-- Compactness and local geodesic boundary give finiteness of actual boundary components. -/
theorem finite_boundary_components (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    Finite (ConnectedComponents (boundary Γ C)) := by
  have := boundary_compact Γ C hQ
  have := boundary_locallyConnected Γ C hInv hc hgeo
  infer_instance


lemma frontier_invariant (C : Set ℍ) (hInv : Invariant Γ C) :
    Invariant Γ (frontier C) := by
  intro γ z hz
  rw [← preimage_frontier Γ C hInv] at hz ⊢
  change OrbitSurface.projection Γ (γ • z) ∈ frontier (imageDomain Γ C)
  rw [OrbitSurface.projection_smul]
  exact hz

lemma smul_boundaryLine (C : Set ℍ) (hInv : Invariant Γ C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) (γ : Γ) :
    range (conjugateAxis (γ * P)) ⊆ frontier C := by
  rintro _ ⟨t, rfl⟩
  simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using
    frontier_invariant Γ C hInv γ _ (hP (mem_range_self t))

/-- The image is a set in the actual boundary, not a replacement carrier. -/
def boundaryLineTrace (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (P : SL(2, ℝ)) : Set (boundary Γ C) :=
  boundaryProjection Γ C hInv hc '' boundaryLine C P

lemma boundaryLineTrace_open (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsOpen (boundaryLineTrace Γ C hInv hc P) :=
  (boundaryProjection_openQuotient Γ C hInv hc).isOpenMap _
    (boundaryLine_isClopen C hgeo P hP).isOpen

lemma boundaryLineTrace_mem_iff (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) (z : boundary Γ C) :
    z ∈ boundaryLineTrace Γ C hInv hc P ↔
      ∃ t : ℝ, OrbitSurface.projection Γ (conjugateAxis P t) = z.val.val := by
  constructor
  · rintro ⟨w, ⟨t, ht⟩, he⟩
    exact ⟨t, ht ▸ congrArg (fun x : boundary Γ C => x.val.val) he⟩
  · rintro ⟨t, ht⟩
    exact ⟨boundaryLineParam C P hP t, mem_range_self t,
      Subtype.ext (Subtype.ext ht)⟩

lemma boundaryLineTrace_eq_of_meet (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (P Q : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C)
    (hQ : range (conjugateAxis Q) ⊆ frontier C)
    (hne : (boundaryLineTrace Γ C hInv hc P ∩ boundaryLineTrace Γ C hInv hc Q).Nonempty) :
    boundaryLineTrace Γ C hInv hc P = boundaryLineTrace Γ C hInv hc Q := by
  obtain ⟨z, hzP, hzQ⟩ := hne
  obtain ⟨s, hs⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc P hP z).mp hzP
  obtain ⟨t, ht⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc Q hQ z).mp hzQ
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (hs.trans ht.symm)
  have hline : range (conjugateAxis (γ * P)) = range (conjugateAxis Q) :=
    boundaryLine_eq_of_meet C hgeo _ _ (smul_boundaryLine Γ C hInv P hP γ) hQ
      ⟨conjugateAxis Q t,
        ⟨s, by simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using hγ⟩, mem_range_self t⟩
  ext w
  rw [boundaryLineTrace_mem_iff Γ C hInv hc P hP,
    boundaryLineTrace_mem_iff Γ C hInv hc Q hQ]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨v, hv⟩ := hline ▸ mem_range_self (f := conjugateAxis (γ * P)) r
    refine ⟨v, ?_⟩
    rw [hv]
    simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using
      (OrbitSurface.projection_smul Γ γ (conjugateAxis P r)).trans hr
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hline.symm ▸ mem_range_self (f := conjugateAxis Q) v
    refine ⟨r, ?_⟩
    have he := congrArg (OrbitSurface.projection Γ) hr
    have he' : OrbitSurface.projection Γ (γ • conjugateAxis P r) = w.val.val := by
      simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using he.trans hv
    exact (OrbitSurface.projection_smul Γ γ (conjugateAxis P r)).symm.trans he'

lemma boundaryLineTrace_isClopen (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsClopen (boundaryLineTrace Γ C hInv hc P) := by
  refine ⟨isOpen_compl_iff.mp ?_, boundaryLineTrace_open Γ C hInv hc hgeo P hP⟩
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨w, hw⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective z
  obtain ⟨Q, hwQ, hQ⟩ := normalized_complete_boundary C hgeo w w.property
  have hzQ : z ∈ boundaryLineTrace Γ C hInv hc Q := ⟨w, hwQ, hw⟩
  apply Filter.mem_of_superset ((boundaryLineTrace_open Γ C hInv hc hgeo Q hQ).mem_nhds hzQ)
  intro v hvQ hvP
  have he := boundaryLineTrace_eq_of_meet Γ C hInv hc hgeo P Q hP hQ ⟨v, hvP, hvQ⟩
  exact hz (he.symm ▸ hzQ)

lemma boundaryLineTrace_isConnected (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsConnected (boundaryLineTrace Γ C hInv hc P) :=
  (boundaryLine_isConnected C P hP).image _
    (boundaryProjection_openQuotient Γ C hInv hc).continuous.continuousOn

theorem boundaryLineTrace_eq_component (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (z : boundary Γ C)
    (hz : z ∈ boundaryLineTrace Γ C hInv hc P) :
    boundaryLineTrace Γ C hInv hc P = connectedComponent z :=
  ((boundaryLineTrace_isConnected Γ C hInv hc P hP).subset_connectedComponent hz).antisymm
    ((boundaryLineTrace_isClopen Γ C hInv hc hgeo P hP).connectedComponent_subset hz)

lemma boundaryLineTrace_compact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsCompact (boundaryLineTrace Γ C hInv hc P) := by
  have := boundary_compact Γ C hQ
  exact (boundaryLineTrace_isClopen Γ C hInv hc hgeo P hP).isClosed.isCompact

end WP.Geometry.HyperbolicModel.ConvexDomain
