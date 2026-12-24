import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AnnularEndHomeomorph
import Papers.WP.Proof.Geometry.ActualCoreFunnelCylinder
import Papers.WP.Proof.Geometry.ActualCoreFunnelImages
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders

/-! The exact exterior of a finite-area actual core with one physical
boundary consists of its uncut full funnel and its deep original cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.ComplexPhaseHomotopy
open WP.External.HyperbolicPacking WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.CompactCoreBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The unique actual boundary supplies the whole projected physical funnel. -/
theorem image_wallOutside_eq_of_single_core_boundary
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1) (i : BoundaryWall C) :
    OrbitSurface.projection Γ '' wallOutside C o ho i = (imageDomain Γ C)ᶜ := by
  let π := OrbitSurface.projection Γ
  let : Subsingleton (ConnectedComponents (boundary Γ C)) :=
    (Nat.card_eq_one_iff_unique.mp hOne).1
  have hTrace (j : BoundaryWall C) : ∃ z : boundary Γ C,
      boundaryLineTrace Γ C hInv hc (wallFrame C o ho j) = connectedComponent z := by
    let P := wallFrame C o ho j
    have hP : range (conjugateAxis P) ⊆ frontier C :=
      (wallFrame_spec C o ho j).1 ▸ j.property.choose_spec.2
    let z := boundaryProjection Γ C hInv hc ⟨conjugateAxis P 0,hP (mem_range_self 0)⟩
    refine ⟨z,boundaryLineTrace_eq_component Γ C hInv hc hgeo P hP z ?_⟩
    exact (boundaryLineTrace_mem_iff Γ C hInv hc P hP z).mpr ⟨0,rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩ hP
    have hxC : x ∈ C := by
      rw [← preimage_imageDomain Γ C hInv]
      exact hP
    exact disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hx hxC
  · intro p hp
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
    have hx : x ∉ C := fun h => hp (mem_image_of_mem π h)
    obtain ⟨j,hX⟩ := outside_covered_by_walls C hc hgeo o ho x hx
    obtain ⟨zI,hI⟩ := hTrace i
    obtain ⟨zJ,hJ⟩ := hTrace j
    have hSame : connectedComponent zI = connectedComponent zJ :=
      (ConnectedComponents.coe_eq_coe).mp (Subsingleton.elim _ _)
    have hI' : zJ ∈ boundaryLineTrace Γ C hInv hc (wallFrame C o ho i) := by
      rw [hI,hSame]
      exact mem_connectedComponent
    have hJ' : zJ ∈ boundaryLineTrace Γ C hInv hc (wallFrame C o ho j) := by
      rw [hJ]
      exact mem_connectedComponent
    have hi : range (conjugateAxis (wallFrame C o ho i)) ⊆ frontier C :=
      (wallFrame_spec C o ho i).1 ▸ i.property.choose_spec.2
    have hj : range (conjugateAxis (wallFrame C o ho j)) ⊆ frontier C :=
      (wallFrame_spec C o ho j).1 ▸ j.property.choose_spec.2
    obtain ⟨ti,hti⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc _ hi zJ).mp hI'
    obtain ⟨tj,htj⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc _ hj zJ).mp hJ'
    have hCl (k : BoundaryWall C) (t : ℝ) :
        conjugateAxis (wallFrame C o ho k) t ∈ closure (wallOutside C o ho k) := by
      rw [closure_wallOutside C o ho k]
      exact Or.inr ((wallFrame_spec C o ho k).1 ▸ mem_range_self t)
    obtain ⟨g,hg⟩ := wallTranslate_of_projected_closed_wallOutside_meet Γ C hInv hconv o ho
      hc hgeo i j ⟨zJ.val.val,⟨_,hCl i ti,hti⟩,⟨_,hCl j tj,htj⟩⟩
    refine ⟨g⁻¹ • x,?_ ,OrbitSurface.projection_smul Γ g⁻¹ x⟩
    apply (wallOutside_covariant Γ C hInv hconv o ho g i (g⁻¹ • x)).mp
    rw [hg]
    change g • (g⁻¹ • x) ∈ wallOutside C o ho j
    rwa [smul_inv_smul]

/-- One actual full funnel and the finitely many exact actual cusp regions
have annular topology and leave a compact core truncation. -/
theorem actual_one_funnel_compact_annular_exterior
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (OrbitSurface Γ)),
      (∀ i, IsOpen (U i)) ∧ Pairwise (Disjoint on U) ∧
        (∀ i, Nonempty (PuncturedComplex ≃ₜ U i)) ∧ IsCompact (⋃ i, U i)ᶜ := by
  classical
  obtain ⟨ε,hε,hεSmall,hCompact,hFinite,hInside⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let : Finite (ParabolicCuspClass Γ) := hFinite
  let : Nonempty (ConnectedComponents (boundary Γ C)) := (Nat.card_eq_one_iff_unique.mp hOne).2
  obtain ⟨z⟩ := ConnectedComponents.nonempty_iff_nonempty.mp
    (inferInstance : Nonempty (ConnectedComponents (boundary Γ C)))
  obtain ⟨x,_⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective z
  obtain ⟨P,_,hP⟩ := normalized_complete_boundary C hgeo x.val x.property
  let i : BoundaryWall C := ⟨range (conjugateAxis P),P,rfl,hP⟩
  obtain ⟨u,hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  obtain ⟨hd, eF, _⟩ := actual_wallOutside_open_cylinder Γ C hInv hc hconv hgeo o ho i u (congrArg Set.range hu)
  have hF := image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i
  let U : (ParabolicCuspClass Γ ⊕ Unit) → Set (OrbitSurface Γ) :=
    Sum.elim (cuspClassRegionAt Γ ε) (fun _ => (imageDomain Γ C)ᶜ)
  have hCusp (c : ParabolicCuspClass Γ) :
      cuspClassRegionAt Γ ε c ⊆ imageDomain Γ C := by
    intro y hy
    apply interior_subset
    apply hInside
    rw [parabolicThinPart_eq_cuspClassRegions Γ ε]
    exact mem_iUnion.mpr ⟨c,hy⟩
  have hCover : (⋃ j, U j)ᶜ = imageDomain Γ C \ parabolicThinPart Γ ε := by
    ext y
    rw [mem_compl_iff,mem_iUnion,mem_sdiff,parabolicThinPart_eq_cuspClassRegions]
    constructor
    · intro hy
      refine ⟨?_,?_⟩
      · by_contra h
        exact hy ⟨Sum.inr (),h⟩
      · intro h
        obtain ⟨c,hc⟩ := mem_iUnion.mp h
        exact hy ⟨Sum.inl c,hc⟩
    · rintro ⟨hCore,hCusp⟩ ⟨j,hj⟩
      cases j with
      | inl c => exact hCusp (mem_iUnion.mpr ⟨c,hj⟩)
      | inr t => exact hj hCore
  refine ⟨ParabolicCuspClass Γ ⊕ Unit,Fintype.ofFinite _,U,?_,?_,?_,?_⟩
  · intro j
    cases j with
    | inl c => exact isOpen_cuspClassRegionAt Γ ε c
    | inr t => exact (imageDomain_closed Γ C hInv hc).isOpen_compl
  · intro j k hNe
    cases j with
    | inl c =>
      cases k with
      | inl d =>
        have hNe' : c ≠ d := fun h => hNe (congrArg Sum.inl h)
        exact (cuspClassQuarterRegions_pairwiseDisjoint Γ hNe').mono
          (subset_closure.trans (closure_cuspClassRegionAt_subset_quarter Γ ε hε hεSmall c))
          (subset_closure.trans (closure_cuspClassRegionAt_subset_quarter Γ ε hε hεSmall d))
      | inr t => exact disjoint_left.mpr (fun y hy hz => hz (hCusp c hy))
    | inr t =>
      cases k with
      | inl c => exact disjoint_left.mpr (fun y hy hz => hy (hCusp c hz))
      | inr u => exact (hNe (congrArg Sum.inr (Subsingleton.elim t u))).elim
  · intro j
    cases j with
    | inl c =>
      let γ := cuspClassPrimitive Γ c
      obtain ⟨P,q,hq,hform⟩ := exists_nonzero_parabolic_frame Γ γ.val γ.property
      let f := actualOpenCuspCylinder Γ γ.val P q hform ε
      have hE := actualOpenCuspCylinder_isOpenEmbedding Γ γ.val γ.property P q hform hq ε hε hεSmall.le
      have hRange : range f = cuspClassRegionAt Γ ε c :=
        (range_actualOpenCuspCylinder Γ γ.val P q hform hq ε hε).trans
          (cuspClassRegionAt_representative Γ ε c).symm
      exact ⟨(punctured_plane_homeomorph_period_cylinder q _ hq).trans
        (hE.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange))⟩
    | inr t =>
      let d := (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ))
      have hLen : translationLength d ≠ 0 := (Classification.translationLength_pos d hd).ne'
      exact ⟨(punctured_plane_homeomorph_period_cylinder (translationLength d) 0 hLen).trans
        ((Homeomorph.prodComm _ _).trans (eF.symm.trans (Homeomorph.setCongr hF)))⟩
  · rw [hCover]
    exact hCompact

end WP.V5.Spectral.SchulzeExact
