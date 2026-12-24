import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCyclicContactTransfer
import Papers.WP.Proof.Topology.PlanarSquareNormalization
import Papers.WP.Proof.Topology.PlanarCrosscutClosedCells

/-! Transport of the entire original rendered shell through a supported
cut motion, using the same injective cyclic chart at every step. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain WP.External.ShortLoopStraighteningGeometry
open WP.Topology.ActualEssentialAnnulus WP.Topology.PlanarSquareNormalization WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem chart_extension_exists {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : IsClosed D) (hDU : D ⊆ U) (f : U ≃ₜ U)
    (hFix : ∀ x : U, x.val ∉ D → f x = x) :
    ∃ F : X ≃ₜ X, (∀ x : U, F x.val = (f x).val) ∧ ∀ x ∉ D, F x = x := by
  classical
  let F (x : X) := if hx : x ∈ U then (f ⟨x,hx⟩).val else x
  let G (x : X) := if hx : x ∈ U then (f.symm ⟨x,hx⟩).val else x
  have hF (x : U) : F x.val = (f x).val := dite_eq_left x.property
  have hG (x : U) : G x.val = (f.symm x).val := dite_eq_left x.property
  have hOutsideF (x : X) (hx : x ∉ D) : F x = x := by
    by_cases hxU : x ∈ U
    · exact (hF ⟨x,hxU⟩).trans (congrArg Subtype.val (hFix ⟨x,hxU⟩ hx))
    · exact dite_eq_right hxU
  have hOutsideG (x : X) (hx : x ∉ D) : G x = x := by
    by_cases hxU : x ∈ U
    · have he : f.symm (⟨x,hxU⟩ : U) = ⟨x,hxU⟩ := f.symm_apply_eq.mpr (hFix ⟨x,hxU⟩ hx).symm
      exact (hG ⟨x,hxU⟩).trans (congrArg Subtype.val he)
    · exact dite_eq_right hxU
  have hFG (x : X) : F (G x) = x := by
    by_cases hx : x ∈ U
    · rw [hG (⟨x,hx⟩ : U),hF (f.symm ⟨x,hx⟩),f.apply_symm_apply]
    · have hx' : x ∉ D := fun h => hx (hDU h)
      rw [hOutsideG x hx',hOutsideF x hx']
  have hGF (x : X) : G (F x) = x := by
    by_cases hx : x ∈ U
    · rw [hF (⟨x,hx⟩ : U),hG (f ⟨x,hx⟩),f.symm_apply_apply]
    · have hx' : x ∉ D := fun h => hx (hDU h)
      rw [hOutsideF x hx',hOutsideG x hx']
  have hCont {g : X → X} (hChart : ContinuousOn g U) (hOff : ∀ x ∉ D, g x = x) : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hChart.continuousAt (hU.mem_nhds hx)
    · have hX : x ∈ Dᶜ := fun h => hx (hDU h)
      exact (continuous_id.continuousOn.congr hOff : ContinuousOn g Dᶜ).continuousAt (hD.isOpen_compl.mem_nhds hX)
  have hChartF : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp f.continuous).congr (fun x => (hF x).symm))
  have hChartG : ContinuousOn G U := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp f.symm.continuous).congr (fun x => (hG x).symm))
  let H : X ≃ₜ X := ⟨⟨F,G,hGF,hFG⟩,hCont hChartF hOutsideF,hCont hChartG hOutsideG⟩
  exact ⟨H,hF,hOutsideF⟩

/-- The supported actual motion descends through the original cyclic sheet
and extends to the full render by the identity off its compact support. -/
theorem exists_actual_rendered_homeomorph_of_compact_cut_motion
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (M : CompactCutIsotopy Γ C) (D : Set ℍ) (hD : IsCompact D)
    (hFix : ∀ (t : unitInterval) x, OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' D → M.coverLift (t,x) = x) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
      IsOpen V → InjOn p V → πK '' D ⊆ V →
      let c (y : OrbitSurface K) := (e y).val
      ∃ H : Plane ≃ₜ Plane,
        (∀ x : ℍ, πK x ∈ V → H (c (πK x)) = c (πK (M.coverLift (1,x)))) ∧
        (∀ x ∉ (c ∘ πK) '' D, H x = x) ∧ H '' (c '' V) = c '' V := by
  let π := OrbitSurface.projection Γ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  change ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
    IsOpen V → InjOn p V → πK '' D ⊆ V → _
  intro e V hV hInj hDV
  let c (y : OrbitSurface K) := (e y).val
  let pV (y : V) := p y.val
  let cV (y : V) := c y.val
  let U := range pV
  let W := range cV
  let Q := (c ∘ πK) '' D
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hA (x : OrbitSurface Γ) (hx : x ∉ π '' D) : M.map 1 x = x := by
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ x
    exact (M.coverLift_projected 1 y).symm.trans (congrArg π (hFix 1 y hx))
  have hPV : IsOpenEmbedding pV := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (p.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hInj x.property y.property h))
    ((cyclic_projection_isOpenMap Γ γ).comp hV.isOpenMap_subtype_val)
  have hCO : IsOpenMap (Subtype.val : {z : Plane // z ≠ 0} → Plane) :=
    (isClosed_singleton.isOpen_compl : IsOpen ({(0 : Plane)} : Set Plane)ᶜ).isOpenMap_subtype_val
  have hCV : IsOpenEmbedding cV := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val))
    (Subtype.val_injective.comp (e.injective.comp Subtype.val_injective))
    (hCO.comp (e.isOpenMap.comp hV.isOpenMap_subtype_val))
  let pE : V ≃ₜ U := hPV.isEmbedding.toHomeomorph
  let cE : V ≃ₜ W := hCV.isEmbedding.toHomeomorph
  have hDbase : π '' D ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨πK x,hDV (mem_image_of_mem πK hx)⟩,hP x⟩
  have hDVbase : π '' D ⊆ p '' V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨πK x,hDV (mem_image_of_mem πK hx),hP x⟩
  have hQW : Q ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨πK x,hDV (mem_image_of_mem πK hx)⟩,rfl⟩
  have hQC : IsClosed Q := (hD.image
    (continuous_subtype_val.comp (e.continuous.comp (OrbitSurface.continuous_projection K)))).isClosed
  have hAU : (M.map 1) '' U = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_contra hx
      have hEq : M.map 1 y = y := (M.map 1).injective (hA (M.map 1 y) (fun h => hx (hDbase h)))
      exact hx (hEq.symm ▸ hy)
    · intro hx
      refine ⟨(M.map 1).symm x,?_,(M.map 1).apply_symm_apply x⟩
      by_contra h
      have he := hA ((M.map 1).symm x) (fun h' => h (hDbase h'))
      rw [(M.map 1).apply_symm_apply] at he
      exact h (he ▸ hx)
  let a : U ≃ₜ U := ((M.map 1).image U).trans (Homeomorph.setCongr hAU)
  let r : W ≃ₜ W := ((cE.symm.trans pE).trans a).trans (pE.symm.trans cE)
  have hR (y : V) : r (cE y) = cE (pE.symm (a (pE y))) := by
    simp only [r,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  have hRF (x : W) (hx : x.val ∉ Q) : r x = x := by
    obtain ⟨y,rfl⟩ := cE.surjective x
    have hY : p y.val ∉ π '' D := by
      rintro ⟨z,hz,hpz⟩
      have he : πK z = y.val := hInj (hDV (mem_image_of_mem πK hz)) y.property ((hP z).trans hpz)
      exact hx ⟨z,hz,congrArg c he⟩
    have hF : a (pE y) = pE y := Subtype.ext (hA (p y.val) hY)
    rw [hR,hF,pE.symm_apply_apply]
  obtain ⟨H,hH,hHF⟩ := chart_extension_exists hCV.isOpen_range hQC hQW r hRF
  refine ⟨H,?_,hHF,?_⟩
  · intro x hx
    have hx' := actual_cyclic_sheet_contains_supported_original_lift_motion γ M (π '' D)
      hFix V hV hInj hDVbase x hx 1
    let y : V := ⟨πK x,hx⟩
    let y' : V := ⟨πK (M.coverLift (1,x)),hx'⟩
    have he : pE y' = a (pE y) := by
      apply Subtype.ext
      change p (πK (M.coverLift (1,x))) = M.map 1 (p (πK x))
      rw [hP,hP]
      exact M.coverLift_projected 1 x
    have hE : pE.symm (a (pE y)) = y' := pE.symm_apply_eq.mpr he.symm
    exact (hH (cE y)).trans (congrArg Subtype.val ((hR y).trans (congrArg cE hE)))
  · have hW : c '' V = W := by
      ext x
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩,
        by rintro ⟨y,rfl⟩; exact ⟨y.val,y.property,rfl⟩⟩
    rw [hW]
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hH ⟨y,hy⟩ ▸ (r ⟨y,hy⟩).property,
      fun hx => ⟨(r.symm ⟨x,hx⟩).val,(r.symm ⟨x,hx⟩).property,
        (hH (r.symm ⟨x,hx⟩)).trans (congrArg Subtype.val (r.apply_symm_apply ⟨x,hx⟩))⟩⟩

/-- A planar endpoint homeomorphism preserving the reference disk carries
its outer Jordan contour and the entire rendered shell to their exact
original terminal images. -/
theorem original_rendered_shell_image_of_protected_reference_disk
    (H : Plane ≃ₜ Plane) (J J' : Set Plane) (hJ : IsJordanCurve J) (hImage : H '' J = J')
    {r : ℝ} (hr : 0 < r) (hInside : (0 : Plane) ∈ inside J)
    (hOuter : Disjoint J (closedBall (0 : Plane) r))
    (hFix : ∀ x ∈ closedBall (0 : Plane) r, H x = x) :
    IsJordanCurve J' ∧ (0 : Plane) ∈ inside J' ∧ Disjoint J' (closedBall 0 r) ∧
      closedRegion J' \ closedBall 0 r = H '' (closedRegion J \ closedBall 0 r) := by
  have hBall : H '' closedBall (0 : Plane) r = closedBall (0 : Plane) r := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact (hFix y hy).symm ▸ hy,fun hx => ⟨x,hx,hFix x hx⟩⟩
  have hIn : H '' inside J = inside J' := (image_inside H J).trans (congrArg inside hImage)
  have h0 : H (0 : Plane) = 0 := hFix 0 (mem_closedBall_self hr.le)
  have hJ' : IsJordanCurve J' := by
    obtain ⟨g,hg,hgJ⟩ := hJ
    refine ⟨H ∘ g,⟨H.continuous.comp_continuousOn hg.continuousOn,congrArg H hg.closes,?_⟩,?_⟩
    · intro x hx y hy he
      exact hg.injOn hx hy (H.injective he)
    · calc
        (H ∘ g) '' unitInterval = H '' (g '' unitInterval) := (image_image H g unitInterval).symm
        _ = J' := by rw [hgJ,hImage]
  have hOutside' : Disjoint J' (closedBall (0 : Plane) r) := by
    apply disjoint_left.mpr
    intro x hx hrx
    obtain ⟨y,hy,rfl⟩ := hImage.symm ▸ hx
    have hy' : y = H y := H.injective (hFix (H y) hrx).symm
    exact disjoint_left.mp hOuter hy (hy'.symm ▸ hrx)
  have hFill : H '' closedRegion J = closedRegion J' := by
    change H '' (J ∪ inside J) = J' ∪ inside J'
    rw [image_union,hImage,hIn]
  refine ⟨hJ',h0 ▸ hIn.subset (mem_image_of_mem H hInside),hOutside',?_⟩
  rw [image_sdiff H.injective,hBall,hFill]


/-- The actual re-rendered endpoint still bounds the original protected
round-reference shell in the same injective cyclic cut neighborhood. -/
theorem actual_cut_motion_transports_protected_original_rendered_shell {ι : Type*}
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (M : CompactCutIsotopy Γ C) (D : Set ℍ) (hD : IsCompact D)
    (hSupport : ∀ (t : unitInterval) x,
      OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' D → M.coverLift (t,x) = x)
    (q : ℝ → ℍ) (r : ℝ) (hr : 0 < r) (fixed : ι → Set (OrbitSurface Γ))
    (hFixed : ∀ i x, OrbitSurface.projection Γ x ∈ fixed i → M.coverLift (1,x) = x) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
      IsOpen V → InjOn p V → πK '' D ⊆ V →
      let c (y : OrbitSurface K) := (e y).val
      let J := range (fun t : ℝ => c (πK (q t)))
      let J' := range (fun t : ℝ => c (πK (M.coverLift (1,q t))))
      let B := c ⁻¹' (closedRegion J \ closedBall (0 : Plane) r)
      let B' := c ⁻¹' (closedRegion J' \ closedBall (0 : Plane) r)
      Disjoint ((c ∘ πK) '' D) (closedBall (0 : Plane) r) →
      IsJordanCurve J → (0 : Plane) ∈ inside J → (∀ t, r < ‖c (πK (q t))‖) → B ⊆ V →
      (∀ i, Disjoint (fixed i) (p '' B)) →
      IsJordanCurve J' ∧ (0 : Plane) ∈ inside J' ∧ (∀ t, r < ‖c (πK (M.coverLift (1,q t)))‖) ∧
        B' ⊆ V ∧ ∀ i, Disjoint (fixed i) (p '' B') := by
  let π := OrbitSurface.projection Γ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  change ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
    IsOpen V → InjOn p V → πK '' D ⊆ V → _
  intro e V hV hInj hDV
  let c (y : OrbitSurface K) := (e y).val
  let fR (t : ℝ) := c (πK (q t))
  let fR' (t : ℝ) := c (πK (M.coverLift (1,q t)))
  let B := c ⁻¹' (closedRegion (range fR) \ closedBall (0 : Plane) r)
  let B' := c ⁻¹' (closedRegion (range fR') \ closedBall (0 : Plane) r)
  change Disjoint ((c ∘ πK) '' D) (closedBall (0 : Plane) r) → IsJordanCurve (range fR) → _
  intro hDRef hJ hOrigin hOuter hBV hProtect
  obtain ⟨H,hH,hHF,hHV⟩ := exists_actual_rendered_homeomorph_of_compact_cut_motion
    γ M D hD hSupport e V hV hInj hDV
  have hOldBall : Disjoint (range fR) (closedBall (0 : Plane) r) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ht
    exact (hOuter t).not_ge (by simpa only [mem_closedBall,dist_zero_right] using ht)
  have hOldV (t : ℝ) : πK (q t) ∈ V := hBV ⟨Or.inl (mem_range_self t),fun h =>
    disjoint_left.mp hOldBall (mem_range_self t) h⟩
  have hMap (t : ℝ) : H (fR t) = fR' t := hH (q t) (hOldV t)
  have hTrace : H '' range fR = range fR' := by
    ext y
    exact ⟨by rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,(hMap t).symm⟩,
      by rintro ⟨t,rfl⟩; exact ⟨fR t,mem_range_self t,hMap t⟩⟩
  obtain ⟨hJ',hOrigin',hBoundary',hShellImage⟩ := original_rendered_shell_image_of_protected_reference_disk
    H (range fR) (range fR') hJ hTrace hr hOrigin hOldBall
    (fun x hx => hHF x (fun hd => disjoint_left.mp hDRef hd hx))
  have hOuter' (t : ℝ) : r < ‖fR' t‖ := by
    apply lt_of_not_ge
    intro h
    exact disjoint_left.mp hBoundary' (mem_range_self t) (by simpa only [mem_closedBall,dist_zero_right] using h)
  have hFromOld (y : OrbitSurface K) (hy : y ∈ B') :
      ∃ x : ℍ, πK x ∈ B ∧ πK (M.coverLift (1,x)) = y := by
    have hyH : c y ∈ H '' (closedRegion (range fR) \ closedBall (0 : Plane) r) := hShellImage ▸ hy
    obtain ⟨u,hu,he⟩ := hyH
    have hu0 : u ≠ 0 := fun h => hu.2 (h.symm ▸ mem_closedBall_self hr.le)
    let v : OrbitSurface K := e.symm ⟨u,hu0⟩
    have hv : c v = u := congrArg Subtype.val (e.apply_symm_apply ⟨u,hu0⟩)
    obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective K v
    have hx' : πK x = v := hx
    have hcx : c (πK x) = u := (congrArg c hx').trans hv
    have hxB : πK x ∈ B := by
      change c (πK x) ∈ closedRegion (range fR) \ closedBall (0 : Plane) r
      exact hcx.symm ▸ hu
    refine ⟨x,hxB,Subtype.val_injective.comp e.injective ?_⟩
    change c (πK (M.coverLift (1,x))) = c y
    calc
      c (πK (M.coverLift (1,x))) = H (c (πK x)) := (hH x (hBV hxB)).symm
      _ = c y := (congrArg H hcx).trans he
  have hDbase : π '' D ⊆ p '' V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨πK x,hDV (mem_image_of_mem πK hx),SubgroupLoops.inclusion_projection K Γ hK x⟩
  have hB'V : B' ⊆ V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hFromOld y hy
    exact actual_cyclic_sheet_contains_supported_original_lift_motion γ M (π '' D) hSupport V hV hInj
      hDbase x (hBV hx) 1
  have hProtect' (i : ι) : Disjoint (fixed i) (p '' B') := by
    apply disjoint_left.mpr
    rintro _ hi ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hFromOld y hy
    have hPx (a : ℍ) : p (πK a) = π a := SubgroupLoops.inclusion_projection K Γ hK a
    have hi' : π (M.coverLift (1,x)) ∈ fixed i := hPx _ ▸ hi
    have hStay : M.map 1 (π x) = π (M.coverLift (1,x)) := (M.coverLift_projected 1 x).symm
    have hOne := M.coverLift_projected 1 (M.coverLift (1,x))
    rw [hFixed i _ hi'] at hOne
    have he : π x = π (M.coverLift (1,x)) := (M.map 1).injective (hStay.trans hOne)
    exact disjoint_left.mp (hProtect i) (hPx x ▸ (he.symm ▸ hi')) (mem_image_of_mem p hx)
  exact ⟨hJ',hOrigin',hOuter',hB'V,hProtect'⟩


/-- An outer contour whose closed reference shell lies in the chosen
cyclic chart keeps that entire shell in the same chart after any motion
with compact support there. The round reference may meet its endpoint
contour and every trace disjoint from the original shell and the support
remains disjoint from the resulting shell. -/
theorem actual_cut_motion_retains_closed_rendered_shell {ι : Type*}
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (M : CompactCutIsotopy Γ C) (D : Set ℍ) (hD : IsCompact D)
    (hSupport : ∀ (t : unitInterval) x,
      OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' D → M.coverLift (t,x) = x)
    (q : ℝ → ℍ) (r : ℝ) (fixed : ι → Set (OrbitSurface Γ))
    (hDisjoint : ∀ i, Disjoint (fixed i) (OrbitSurface.projection Γ '' D)) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
      IsOpen V → InjOn p V → πK '' D ⊆ V →
      let c (y : OrbitSurface K) := (e y).val
      let J := range (fun t : ℝ => c (πK (q t)))
      let J' := range (fun t : ℝ => c (πK (M.coverLift (1,q t))))
      let B := c ⁻¹' (closedRegion J \ ball (0 : Plane) r)
      let B' := c ⁻¹' (closedRegion J' \ ball (0 : Plane) r)
      IsJordanCurve J → (0 : Plane) ∈ inside J → (∀ t, r ≤ ‖c (πK (q t))‖) → B ⊆ V →
      (∀ i, Disjoint (fixed i) (p '' B)) →
      IsJordanCurve J' ∧ (0 : Plane) ∈ inside J' ∧ B' ⊆ V ∧ ∀ i, Disjoint (fixed i) (p '' B') := by
  let π := OrbitSurface.projection Γ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  change ∀ (e : OrbitSurface K ≃ₜ {z : Plane // z ≠ 0}) (V : Set (OrbitSurface K)),
    IsOpen V → InjOn p V → πK '' D ⊆ V → _
  intro e V hV hInj hDV
  let c (y : OrbitSurface K) := (e y).val
  let fR (t : ℝ) := c (πK (q t))
  let fR' (t : ℝ) := c (πK (M.coverLift (1,q t)))
  let B := c ⁻¹' (closedRegion (range fR) \ ball (0 : Plane) r)
  let B' := c ⁻¹' (closedRegion (range fR') \ ball (0 : Plane) r)
  change IsJordanCurve (range fR) → _
  intro hJ hOrigin hOuter hBV hProtect
  obtain ⟨H,hH,hHF,_⟩ := exists_actual_rendered_homeomorph_of_compact_cut_motion
    γ M D hD hSupport e V hV hInj hDV
  have hOldV (t : ℝ) : πK (q t) ∈ V := by
    apply hBV
    refine ⟨Or.inl (mem_range_self t),?_⟩
    change fR t ∉ ball (0 : Plane) r
    rw [mem_ball,dist_zero_right]
    exact (hOuter t).not_gt
  have hMap (t : ℝ) : H (fR t) = fR' t := hH (q t) (hOldV t)
  have hTrace : H '' range fR = range fR' := by
    ext y
    exact ⟨by rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,(hMap t).symm⟩,
      by rintro ⟨t,rfl⟩; exact ⟨fR t,mem_range_self t,hMap t⟩⟩
  have hIn : H '' inside (range fR) = inside (range fR') := (image_inside H _).trans (congrArg inside hTrace)
  have h0 : H (0 : Plane) = 0 := hHF 0 (by
    rintro ⟨x,hx,he⟩
    exact (e (πK x)).property he)
  have hJ' : IsJordanCurve (range fR') := by
    obtain ⟨g,hg,hgJ⟩ := hJ
    refine ⟨H ∘ g,⟨H.continuous.comp_continuousOn hg.continuousOn,congrArg H hg.closes,?_⟩,?_⟩
    · intro x hx y hy he
      exact hg.injOn hx hy (H.injective he)
    · calc
        (H ∘ g) '' unitInterval = H '' (g '' unitInterval) := (image_image H g unitInterval).symm
        _ = range fR' := by rw [hgJ,hTrace]
  have hFill : H '' closedRegion (range fR) = closedRegion (range fR') := by
    change H '' (range fR ∪ inside (range fR)) = range fR' ∪ inside (range fR')
    rw [image_union,hTrace,hIn]
  have hShell (y : OrbitSurface K) (hy : y ∈ B') : y ∈ B ∨ y ∈ πK '' D := by
    by_cases he : c y ∈ (c ∘ πK) '' D
    · obtain ⟨x,hx,he'⟩ := he
      exact Or.inr ⟨x,hx,(Subtype.val_injective.comp e.injective) he'⟩
    have hy' : c y ∈ H '' closedRegion (range fR) := hFill.symm ▸ hy.1
    obtain ⟨u,hu,hu'⟩ := hy'
    have hEq : u = c y := H.injective (hu'.trans (hHF (c y) he).symm)
    exact Or.inl ⟨hEq ▸ hu,hy.2⟩
  have hOrigin' : (0 : Plane) ∈ inside (range fR') := by
    have he : H (0 : Plane) ∈ inside (range fR') := hIn.subset (mem_image_of_mem H hOrigin)
    exact h0 ▸ he
  refine ⟨hJ',hOrigin',fun y hy => (hShell y hy).elim (fun h => hBV h) (fun h => hDV h),?_⟩
  intro i
  apply disjoint_left.mpr
  rintro _ hi ⟨y,hy,rfl⟩
  rcases hShell y hy with h | ⟨x,hx,rfl⟩
  · exact disjoint_left.mp (hProtect i) hi (mem_image_of_mem p h)
  · have hEq : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
    exact disjoint_left.mp (hDisjoint i) (hEq ▸ hi) (mem_image_of_mem π hx)

end WP.Spectral.RelativeGeodesic
