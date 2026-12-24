import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCollarSeamChoice
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Topology.Crosscut.ConvexBoundaryEntry

/-! A lifted disk closed by a physical waist subarc has only its proper
arc as relative frontier. Its closed and regular-closed properties
descend to the original actual quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric MeasureTheory _root_.Topology unitInterval
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

private theorem relative_frontier_convex_disk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C K P A : Set E} (hConv : Convex ℝ C)
    (hCDense : C ⊆ closure (interior C)) (hKC : K ⊆ C)
    (hK : IsClosed K) (hReg : closure (interior K) = K)
    (hFront : frontier K = P ∪ A) (hP : IsClosed P) (hA : A ⊆ (interior C)ᶜ)
    (hPDense : P ⊆ closure (P ∩ interior C)) :
    let L := (Subtype.val : C → E) ⁻¹' K
    closure (interior L) = L ∧ frontier L = (Subtype.val : C → E) ⁻¹' P := by
  let f : C → E := Subtype.val
  let L := f ⁻¹' K
  have hL : IsClosed L := hK.preimage continuous_subtype_val
  have hLiftInterior : f ⁻¹' interior K ⊆ interior L :=
    interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_subtype_val)
  have hImageEq (U : Set E) (hU : U ⊆ C) : f '' (f ⁻¹' U) = U := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hU]
  have hInducedClosure (U : Set E) (hU : U ⊆ C) :
      closure (f ⁻¹' U) = f ⁻¹' closure U := by
    rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hImageEq U hU]
  have hLReg : closure (interior L) = L := by
    refine Subset.antisymm (closure_minimal interior_subset hL) ?_
    have hCl := closure_mono hLiftInterior
    rw [hInducedClosure _ (interior_subset.trans hKC), hReg] at hCl
    exact hCl
  have hFrontV : frontier (interior K) ⊆ (interior C)ᶜ ∪ P := by
    have heq : frontier (interior K) = frontier K := by
      unfold frontier
      rw [hReg, interior_interior, hK.closure_eq]
    rw [heq, hFront]
    exact union_subset subset_union_right (hA.trans subset_union_left)
  have hKFront : frontier L ⊆ f ⁻¹' frontier K := by
    intro x hx
    exact ⟨subset_closure (hL.closure_eq.subset hx.1), fun hi => hx.2 (hLiftInterior hi)⟩
  have hIn : f ⁻¹' (P ∩ interior C) ⊆ frontier L := by
    intro x hx
    have hxF : f x ∈ frontier K := hFront.symm ▸ Or.inl hx.1
    refine ⟨subset_closure (hK.closure_eq.subset hxF.1), ?_⟩
    intro hxI
    obtain ⟨U, hU, hUI⟩ :=
      _root_.Topology.IsInducing.subtypeVal.isOpen_iff.mp (isOpen_interior : IsOpen (interior L))
    have hInU : f x ∈ U := by
      change x ∈ f ⁻¹' U
      rwa [hUI]
    have hUK : U ∩ interior C ⊆ K := by
      intro y hy
      let z : C := ⟨y, interior_subset hy.2⟩
      have hz : z ∈ interior L := by rw [← hUI]; exact hy.1
      have hMem : z ∈ L := interior_subset hz
      exact hMem
    exact hxF.2 (interior_maximal hUK (hU.inter isOpen_interior) ⟨hInU, hx.2⟩)
  refine ⟨hLReg, Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_contra hNot
    have hxF : f x ∈ frontier K := hKFront hx
    have hxCl : f x ∈ closure (interior K) := hReg.symm ▸ hK.closure_eq.subset hxF.1
    obtain ⟨r, hr, hCap⟩ := WP.Topology.DiskCrosscut.convex_boundary_entry
      hConv.interior isOpen_interior (interior_mono hKC) hP hFrontV hxCl hNot
    have hClose : ball (f x) r ∩ C ⊆ K := by
      intro y hy
      have hyCl : y ∈ closure (ball (f x) r ∩ interior C) := by
        apply _root_.mem_closure_iff.mpr
        intro V hV hyV
        obtain ⟨z, hz, hInt⟩ := _root_.mem_closure_iff.mp (hCDense hy.2)
          (V ∩ ball (f x) r) (hV.inter isOpen_ball) ⟨hyV, hy.1⟩
        exact ⟨z, hz.1, hz.2, hInt⟩
      exact closure_minimal (hCap.trans interior_subset) hK hyCl
    have hBall : f ⁻¹' ball (f x) r ⊆ L := fun y hy => hClose ⟨hy, y.property⟩
    exact hx.2 (interior_maximal hBall (isOpen_ball.preimage continuous_subtype_val)
      (mem_ball_self hr))
  · have hCl := closure_mono hIn
    rw [isClosed_frontier.closure_eq, hInducedClosure _ (inter_subset_right.trans interior_subset)]
      at hCl
    exact (preimage_mono hPDense).trans hCl

private theorem frontier_image_of_local_injectivity
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) {K U : Set X}
    (hK : IsCompact K) (hKC : IsClosed K) (hKreg : closure (interior K) = K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hI : InjOn f U) :
    IsClosed (f '' K) ∧ closure (interior (f '' K)) = f '' K ∧
      frontier (f '' K) = f '' frontier K := by
  have hc : IsClosed (f '' K) := (hK.image hf).isClosed
  have hi : f '' interior K = interior (f '' K) := by
    refine Subset.antisymm (interior_maximal (image_mono interior_subset) (ho _ isOpen_interior)) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hNear : U ∩ f ⁻¹' interior (f '' K) ⊆ K := by
      rintro u ⟨hu, hup⟩
      obtain ⟨v, hv, hvu⟩ := interior_subset hup
      exact hI hu (hKU hv) hvu.symm ▸ hv
    exact ⟨x, interior_maximal hNear (hU.inter (isOpen_interior.preimage hf))
      ⟨hKU hx, hy⟩, rfl⟩
  refine ⟨hc, ?_, ?_⟩
  · refine Subset.antisymm (closure_minimal interior_subset hc) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← hi]
    exact mem_closure_image hf.continuousAt (hKreg.symm ▸ hx)
  · rw [frontier, hc.closure_eq, ← hi, frontier, hKC.closure_eq]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun hi => hn ⟨x, hi, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨v, hv, he⟩
      exact hxi (hI (hKU (interior_subset hv)) (hKU hx) he ▸ hv)

section ActualDisk

open WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "π" => OrbitSurface.projection Γ

/-- If the ambient boundary of a lifted disk consists of the proper arc and
a physical waist subarc, the disk on the actual piece has exactly the
proper arc as relative frontier. The waist interval is filled all the
way to the physical boundary. -/
theorem finiteCut_returning_disk_relative_frontier
    (a : C(unitInterval, X)) (ha : smoothProperArc Γ C a) (base : C)
    (K : Set ℍ) (hK : IsCompact K) (hKC : K ⊆ C) (hInj : InjOn π K)
    (hReg : closure (interior K) = K)
    (Q : Set (OrbitSurface Γ)) (hQ : Q ⊆ frontier (imageDomain Γ C))
    (hProj : π '' frontier K = Subtype.val '' range a ∪ Q) :
    let L := projection Γ C base '' K
    IsClosed L ∧ closure (interior L) = L ∧ frontier L = range a := by
  let L := projection Γ C base '' K
  change IsClosed L ∧ closure (interior L) = L ∧ frontier L = range a
  have hInv : Invariant Γ C := pieceDomain_invariant Δ F z
  have hFrontK : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  let P := frontier K ∩ π ⁻¹' (Subtype.val '' range a)
  let A := frontier K ∩ π ⁻¹' Q
  have hPK : P ⊆ K := inter_subset_left.trans hFrontK
  have hPC : P ⊆ C := hPK.trans hKC
  have hPF : IsCompact P := by
    have hClosed := ((isCompact_range a.continuous).image continuous_subtype_val).isClosed
    exact hK.of_isClosed_subset
      (isClosed_frontier.inter (hClosed.preimage (OrbitSurface.continuous_projection Γ))) hPK
  have hFront : frontier K = P ∪ A := by
    refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
    intro x hx
    have hpx : π x ∈ Subtype.val '' range a ∪ Q := hProj ▸ mem_image_of_mem π hx
    exact hpx.elim (fun hp => Or.inl ⟨hx, hp⟩) (fun hq => Or.inr ⟨hx, hq⟩)
  have hPProj : π '' P = Subtype.val '' range a := by
    refine Subset.antisymm (image_preimage_subset _ _ |> fun h =>
      (image_mono inter_subset_right).trans h) ?_
    intro x hx
    have hxF : x ∈ π '' frontier K := hProj.symm ▸ Or.inl hx
    obtain ⟨y, hy, rfl⟩ := hxF
    exact ⟨y, ⟨hy, hx⟩, rfl⟩
  have hAFront : A ⊆ frontier C := by
    intro x hx
    have hxF : π x ∈ frontier (imageDomain Γ C) := hQ hx.2
    change x ∈ π ⁻¹' frontier (imageDomain Γ C) at hxF
    rwa [preimage_frontier Γ C hInv] at hxF
  let pr : P → OrbitSurface Γ := π ∘ Subtype.val
  have hpCont : Continuous pr := (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
  have hpInj : Function.Injective pr := fun x y h => Subtype.ext
    (hInj (hPK x.property) (hPK y.property) h)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hPF
  let e : P ≃ₜ range pr := (hpCont.isClosedEmbedding hpInj).isEmbedding.toHomeomorph
  have hRange : range pr = π '' P := by
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; exact ⟨p.val, p.property, rfl⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩⟩
  have hArcIn (t : unitInterval) : (a t).val ∈ range pr := by
    rw [hRange, hPProj]
    exact ⟨a t, mem_range_self t, rfl⟩
  let arcLift : unitInterval → ℍ :=
    fun t => (e.symm ⟨(a t).val, hArcIn t⟩).val
  have hLiftCont : Continuous arcLift :=
    (continuous_subtype_val.comp e.symm.continuous).comp
      ((continuous_subtype_val.comp a.continuous).subtype_mk _)
  have hLiftProj (t : unitInterval) : π (arcLift t) = (a t).val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨(a t).val, hArcIn t⟩)
  have hLiftRange : range arcLift = P := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact (e.symm ⟨(a t).val, hArcIn t⟩).property
    · intro x hx
      obtain ⟨_, ⟨t, rfl⟩, he⟩ := hx.2
      have hL : arcLift t ∈ P := (e.symm ⟨(a t).val, hArcIn t⟩).property
      exact ⟨t, hInj (hPK hL) (hPK hx) ((hLiftProj t).trans he)⟩
  have hPDense : P ⊆ closure (P ∩ interior C) := by
    rw [← hLiftRange]
    rintro _ ⟨t, rfl⟩
    have hDom : t ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
      exact ⟨t.property.1, t.property.2⟩
    refine (closure_mono (show arcLift '' Ioo (0 : unitInterval) 1 ⊆
      range arcLift ∩ interior C from ?_)) (mem_closure_image hLiftCont.continuousAt hDom)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_range_self u, ?_⟩
    rw [← preimage_interior Γ C hInv]
    change π (arcLift u) ∈ interior (imageDomain Γ C)
    rw [hLiftProj]
    exact ha.2.2.2.1 u hu
  have hKleinI : klein ⁻¹' interior (klein '' C) = interior C := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
      continuous_klein, preimage_image_eq _ klein_injective]
  have hKleinInt : klein '' interior C ⊆ interior (klein '' C) :=
    interior_maximal (image_mono interior_subset)
      (klein_chart_openEmbedding.isOpenMap _ isOpen_interior)
  have hCDense : klein '' C ⊆ closure (interior (klein '' C)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hDense : C ⊆ closure (interior C) := by
      change closure (cutComponent Δ F z) ⊆ _
      exact closure_mono (interior_maximal subset_closure (cutComponent_open Δ F z))
    exact (closure_mono hKleinInt) (mem_closure_image continuous_klein.continuousAt (hDense hx))
  obtain ⟨hKp, hKreg, hKfr⟩ := frontier_image_of_local_injectivity
    klein continuous_klein klein_chart_openEmbedding.isOpenMap hK hK.isClosed hReg
    isOpen_univ (subset_univ K) klein_injective.injOn
  have hAp : klein '' A ⊆ (interior (klein '' C))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxI
    have hxI' : x ∈ klein ⁻¹' interior (klein '' C) := hxI
    rw [hKleinI] at hxI'
    exact (hAFront hx).2 hxI'
  have hPp : klein '' P ⊆ closure ((klein '' P) ∩ interior (klein '' C)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hMap : klein '' (P ∩ interior C) ⊆ (klein '' P) ∩ interior (klein '' C) := by
      rintro _ ⟨y, ⟨hy, hyInt⟩, rfl⟩
      exact ⟨mem_image_of_mem klein hy, hKleinInt (mem_image_of_mem klein hyInt)⟩
    exact (closure_mono hMap) (mem_closure_image continuous_klein.continuousAt (hPDense hx))
  obtain ⟨hPlaneReg, hPlaneFront⟩ := relative_frontier_convex_disk
    (pieceDomain_klein_convex Δ F z) hCDense (image_mono hKC) hKp hKreg
    (by rw [hKfr, hFront, image_union]) (hPF.image continuous_klein).isClosed hAp hPp
  let i : C → ℂ := klein ∘ Subtype.val
  have hi : IsEmbedding i := klein_chart_openEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hiR : range i = klein '' C := by rw [range_comp, Subtype.range_coe]
  let c : C ≃ₜ (klein '' C) := hi.toHomeomorph.trans (Homeomorph.setCongr hiR)
  let B := (Subtype.val : C → ℍ) ⁻¹' K
  have hB : IsClosed B := hK.isClosed.preimage continuous_subtype_val
  have hBc : IsCompact B := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    change IsCompact ((Subtype.val : C → ℍ) '' ((Subtype.val : C → ℍ) ⁻¹' K))
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hKC]
    exact hK)
  have hBpre : c ⁻¹' (Subtype.val ⁻¹' (klein '' K)) = B := by
    ext x
    change klein x.val ∈ klein '' K ↔ x.val ∈ K
    exact klein_injective.mem_set_image
  have hPpre : c ⁻¹' (Subtype.val ⁻¹' (klein '' P)) =
      ((Subtype.val : C → ℍ) ⁻¹' P) := by
    ext x
    change klein x.val ∈ klein '' P ↔ x.val ∈ P
    exact klein_injective.mem_set_image
  have hBreg : closure (interior B) = B := by
    rw [← hBpre, ← c.preimage_interior, ← c.preimage_closure, hPlaneReg]
  have hBF : frontier B = (Subtype.val : C → ℍ) ⁻¹' P := by
    rw [← hBpre, ← c.preimage_frontier, hPlaneFront, hPpre]
  obtain ⟨U, hU, hKU, hUInj⟩ := exists_open_projection_injOn_of_compact Γ K hK hInj
  let f := restrictedProjection Γ C
  obtain ⟨hImgClosed, hImgReg, hImgFront⟩ := frontier_image_of_local_injectivity
    f (continuous_restrictedProjection Γ C) (restrictedProjection_openQuotient Γ C hInv).isOpenMap
    hBc hB hBreg (hU.preimage continuous_subtype_val) (preimage_mono hKU)
    (fun x hx y hy he => Subtype.ext (hUInj hx hy (congrArg Subtype.val he)))
  have hL : L = f '' B := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hKC hu⟩, hu, (projection_of_mem Γ C base u (hKC hu)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, hu, projection_of_mem Γ C base u.val u.property⟩
  rw [hL]
  refine ⟨hImgClosed, hImgReg, hImgFront.trans ?_⟩
  rw [hBF]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := hPProj ▸ mem_image_of_mem π hp
    obtain ⟨y, hy, hyE⟩ := h
    have heq : y = f p := Subtype.ext hyE
    exact heq ▸ hy
  · intro hx
    have h : x.val ∈ π '' P := hPProj.symm ▸ mem_image_of_mem Subtype.val hx
    obtain ⟨p, hp, he⟩ := h
    exact ⟨⟨p, hPC hp⟩, hp, Subtype.ext he⟩

include hz in
/-- A non-exiting actual proper arc bounds a relative disk in the cut.
The area is charged once to that arc's original interior trace. -/
theorem finiteCut_nonexiting_arc_relative_disk
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (a : C(unitInterval, X)) (ha : smoothProperArc Γ C a)
    (δ : ℝ) (hδ : 0 < δ)
    (hShort : ∀ k : ConnectedComponents (boundary Γ C),
      finiteCutBoundaryPeriod Δ F hs hd z hz k ≤ δ)
    (hNoExit : ¬ ∃ t : unitInterval, cutClosingCollarWidth δ ≤ dist (a 0) (a t) ∧
      cutClosingCollarWidth δ ≤ dist (a t) (a 1))
    (hFinite : (Measure.hausdorffMeasure 1 : Measure X) (range a ∩ relativeInterior Γ C) ≠ ⊤) :
    ∃ K : Set X, IsClosed K ∧ closure (interior K) = K ∧ frontier K = range a ∧
      (canonicalArea Γ C).real K ≤
        2 * ((Measure.hausdorffMeasure 1 : Measure X) (range a ∩ relativeInterior Γ C)).toReal := by
  let ν : Measure X := Measure.hausdorffMeasure 1
  have _ : NullSingletonClass ν := Measure.nullSingletonClass_hausdorff X (by norm_num)
  have hSame : ν (range a) = ν (range a ∩ relativeInterior Γ C) := by
    have hRange : range a ⊆ (range a ∩ relativeInterior Γ C) ∪ ({a 0} ∪ {a 1}) := by
      rintro _ ⟨u, rfl⟩
      by_cases h0 : u = 0
      · exact Or.inr (Or.inl (by simp [h0]))
      by_cases h1 : u = 1
      · exact Or.inr (Or.inr (by simp [h1]))
      exact Or.inl ⟨mem_range_self u, ha.2.2.2.1 u
        ⟨lt_of_le_of_ne u.property.1 (fun h => h0 h.symm),
          lt_of_le_of_ne u.property.2 h1⟩⟩
    have hZero : ν ({a 0} ∪ {a 1}) = 0 := by
      apply le_antisymm _ zero_le
      simpa only [measure_singleton, add_zero] using
        (measure_union_le (μ := ν) ({a 0} : Set X) {a 1})
    refine le_antisymm ((measure_mono hRange).trans ?_) (measure_mono inter_subset_left)
    exact (measure_union_le _ _).trans_eq (by rw [hZero, add_zero])
  have hFin : ν (range a) ≠ ⊤ := by rw [hSame]; exact hFinite
  obtain ⟨L, s, t, _, hL, hLC, hI, hW, hLF, hArea, hReg⟩ :=
    finiteCut_nonexiting_arc_disk_area_le Δ F hs hd z hz a ha δ hδ hShort hNoExit hFin
  have hMapBoundary : π '' frontier C ⊆ frontier (imageDomain Γ C) := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ π ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hx
  have hSlice := (image_mono hW).trans hMapBoundary
  let base : C := ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩
  obtain ⟨hClosed, hInt, hFront⟩ := finiteCut_returning_disk_relative_frontier
    Δ F z a ha base L hL hLC hI hReg _ hSlice hLF
  refine ⟨projection Γ C base '' L, hClosed, hInt, hFront, ?_⟩
  have hBound : (2 : ℝ≥0∞) * ν (range a) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hFin
  have hr := ENNReal.toReal_mono hBound hArea
  rw [ENNReal.toReal_mul, hSame] at hr
  change (canonicalArea Γ C (projection Γ C base '' L)).toReal ≤ _
  simpa [base, ν] using hr

end ActualDisk

end WP.Spectral.RelativeGeodesic
