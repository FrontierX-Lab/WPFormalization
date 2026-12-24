import Papers.WP.Proof.Local.CutNielsen.Scope
import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

/-! The actual cut component upstairs and downstairs have the same
physical area, via one measurable transversal used for both projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

@[simp] theorem componentCover_projection (x : ℍ) :
    componentCover Gamma cut c (projection (componentSurface Gamma cut c) x) =
      projection Gamma x := rfl

private theorem projection_componentRegion_invariant {x y : ℍ}
    (hx : x ∈ componentRegion Gamma cut c)
    (hxy : projection (componentSurface Gamma cut c) x =
      projection (componentSurface Gamma cut c) y) :
    y ∈ componentRegion Gamma cut c := by
  obtain ⟨d,hd⟩ := (projection_eq_iff (componentSurface Gamma cut c) x y).mp hxy
  let H := componentStabilizer Gamma cut c
  let g := (subgroupDeckEquiv Gamma H).symm d
  have hv : ((g : Deck Gamma) : PSL2) = (d : PSL2) := by
    rw [← subgroupDeckEquiv_val Gamma H g, MulEquiv.apply_symm_apply]
  have he := (mem_componentStabilizer_iff_region Gamma cut c g.val).mp g.property
  rw [← he]
  exact ⟨x,hx,by
    rw [hv]
    exact hd⟩

private theorem projection_component_eq_of_ambient_eq {x y : ℍ}
    (hx : x ∈ componentRegion Gamma cut c) (hy : y ∈ componentRegion Gamma cut c)
    (hxy : projection Gamma x = projection Gamma y) :
    projection (componentSurface Gamma cut c) x =
      projection (componentSurface Gamma cut c) y := by
  obtain ⟨d,hd⟩ := (projection_eq_iff Gamma x y).mp hxy
  have hk : d ∈ componentStabilizer Gamma cut c :=
    mem_componentStabilizer_of_point Gamma cut c d x hx (hd.symm ▸ hy)
  let g := subgroupDeckEquiv Gamma (componentStabilizer Gamma cut c) ⟨d,hk⟩
  exact (projection_eq_iff _ _ _).mpr ⟨g,hd⟩

/-- The inclusion of the same open component in its original quotient
preserves physical area, for every Borel observation on the ambient quotient. -/
theorem componentCover_open_area (QG : QuotientGeometrySpecification Gamma)
    (QH : QuotientGeometrySpecification (componentSurface Gamma cut c)) :
    Measure.map (componentCover Gamma cut c)
      ((area (componentSurface Gamma cut c)).restrict
        (projection (componentSurface Gamma cut c) '' componentRegion Gamma cut c)) =
        (area Gamma).restrict (projection Gamma '' componentRegion Gamma cut c) := by
  let H := componentSurface Gamma cut c
  let U := componentRegion Gamma cut c
  let E := componentCover Gamma cut c
  have hE : Measurable E := measurable_subgroupCover Gamma (componentStabilizer Gamma cut c)
  rcases QG with ⟨_,_,_,_,_,_,_,hAreaG⟩
  rcases QH with ⟨_,_,_,_,hD,hInj,hSurj,hAreaH⟩
  ext A hA
  let S := dirichletDomain H ∩ (U ∩ projection Gamma ⁻¹' A)
  have hMeas : MeasurableSet S := hD.inter
    ((componentRegion_isOpen Gamma cut c).measurableSet.inter ((measurable_projection Gamma) hA))
  have hHI : Set.InjOn (projection H) S := hInj.mono inter_subset_left
  have hGI : Set.InjOn (projection Gamma) S := by
    intro x hx y hy he
    exact hHI hx hy (projection_component_eq_of_ambient_eq Gamma cut c hx.2.1 hy.2.1 he)
  have hRep (z : ℍ) (hz : z ∈ U) (hA' : projection Gamma z ∈ A) :
      ∃ w ∈ S, projection H w = projection H z ∧ projection Gamma w = projection Gamma z := by
    have hp : projection H z ∈ projection H '' dirichletDomain H := by
      rw [show projection H '' dirichletDomain H = univ from hSurj]
      trivial
    obtain ⟨w,hw,hwp⟩ := hp
    have hwU := projection_componentRegion_invariant Gamma cut c hz hwp.symm
    have hg := congrArg E hwp
    change projection Gamma w = projection Gamma z at hg
    refine ⟨w,⟨hw,hwU,?_⟩,hwp,hg⟩
    change projection Gamma w ∈ A
    rwa [hg]
  have hHImage : projection H '' S = (E ⁻¹' A) ∩ projection H '' U := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.2.2,mem_image_of_mem _ hz.2.1⟩
    · rintro _ ⟨hA',⟨z,hz,rfl⟩⟩
      obtain ⟨w,hw,hwp,_⟩ := hRep z hz hA'
      exact ⟨w,hw,hwp⟩
  have hGImage : projection Gamma '' S = A ∩ projection Gamma '' U := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.2.2,mem_image_of_mem _ hz.2.1⟩
    · rintro _ ⟨hA',⟨z,hz,rfl⟩⟩
      obtain ⟨w,hw,_,hwp⟩ := hRep z hz hA'
      exact ⟨w,hw,hwp⟩
  change (Measure.map E ((area H).restrict (projection H '' U))) A =
    ((area Gamma).restrict (projection Gamma '' U)) A
  rw [Measure.map_apply hE hA,Measure.restrict_apply (hE hA),Measure.restrict_apply hA,
    ← hHImage,← hGImage,hAreaH S hMeas hHI,hAreaG S hMeas hGI]


theorem component_frontier_subset_ambient_cut :
    frontier (componentRegion Gamma cut c) ⊆ projection Gamma ⁻¹' downstairsCut Gamma cut := by
  intro x hx
  by_contra hn
  have hCut : x ∈ cutOpen Gamma cut := hn
  let d := ConnectedComponents.mk (⟨x,hCut⟩ : CutPoint Gamma cut)
  have hxD : x ∈ componentRegion Gamma cut d := ⟨hCut,rfl⟩
  obtain ⟨z,hzD,hzC⟩ :=
    mem_closure_iff_nhds.mp (frontier_subset_closure hx) _
      ((componentRegion_isOpen Gamma cut d).mem_nhds hxD)
  have he : d = c := hzD.2.symm.trans hzC.2
  exact hx.2 (by rw [(componentRegion_isOpen Gamma cut c).interior_eq]; exact he ▸ hxD)

theorem component_frontier_volume_zero :
    volume (frontier (componentRegion Gamma cut c)) = 0 := by
  apply measure_mono_null (component_frontier_subset_ambient_cut Gamma cut c)
  let tr (i : Fin m) (g : Deck Gamma) :=
    (fun z : ℍ => (g : PSL2) • z) '' range (cut i).axis
  have hSub : projection Gamma ⁻¹' downstairsCut Gamma cut ⊆ ⋃ i, ⋃ g, tr i g := by
    intro x hx
    rw [preimage_downstairsCut_eq_liftedWalls] at hx
    obtain ⟨L,hL⟩ := mem_iUnion.mp hx
    obtain ⟨i,g,he⟩ := L.property
    change x ∈ L.val at hL
    rw [he] at hL
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨g,hL⟩⟩
  apply measure_mono_null hSub
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro g
  obtain ⟨a,ha,he⟩ := native_lifted_wall_isLine Gamma cut ⟨tr i g,i,g,rfl⟩
  change range a = tr i g at he
  rw [← he]
  obtain ⟨P,hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range a ha
  rw [hP]
  exact WP.Geometry.HyperbolicModel.ConvexDomain.volume_conjugateAxis P

private theorem projection_componentFrontier_invariant {x y : ℍ}
    (hx : x ∈ frontier (componentRegion Gamma cut c))
    (hxy : projection (componentSurface Gamma cut c) x =
      projection (componentSurface Gamma cut c) y) :
    y ∈ frontier (componentRegion Gamma cut c) := by
  obtain ⟨d,hd⟩ := (projection_eq_iff (componentSurface Gamma cut c) x y).mp hxy
  let K := componentStabilizer Gamma cut c
  let g := (subgroupDeckEquiv Gamma K).symm d
  have hv : ((g : Deck Gamma) : PSL2) = (d : PSL2) := by
    rw [← subgroupDeckEquiv_val Gamma K g,MulEquiv.apply_symm_apply]
  have hRegion := (mem_componentStabilizer_iff_region Gamma cut c g.val).mp g.property
  let f : ℍ ≃ₜ ℍ := Homeomorph.smul ((g : Deck Gamma) : PSL2)
  have hf := f.image_frontier (componentRegion Gamma cut c)
  rw [show f '' componentRegion Gamma cut c = componentRegion Gamma cut c from hRegion] at hf
  rw [← hf]
  exact ⟨x,hx,by change ((g : Deck Gamma) : PSL2) • x = y; rw [hv]; exact hd⟩

theorem component_frontier_quotient_area_zero
    (QH : QuotientGeometrySpecification (componentSurface Gamma cut c)) :
    area (componentSurface Gamma cut c)
      (projection (componentSurface Gamma cut c) '' frontier (componentRegion Gamma cut c)) = 0 := by
  let H := componentSurface Gamma cut c
  let F := frontier (componentRegion Gamma cut c)
  let S := dirichletDomain H ∩ F
  rcases QH with ⟨_,_,_,_,hD,hInj,hSurj,hArea⟩
  have hMeas : MeasurableSet S := hD.inter isClosed_frontier.measurableSet
  have hImage : projection H '' S = projection H '' F := by
    apply Subset.antisymm (image_mono inter_subset_right)
    rintro _ ⟨z,hz,rfl⟩
    have hp : projection H z ∈ projection H '' dirichletDomain H := by
      rw [show projection H '' dirichletDomain H = univ from hSurj]
      trivial
    obtain ⟨w,hw,he⟩ := hp
    exact ⟨w,⟨hw,projection_componentFrontier_invariant Gamma cut c hz he.symm⟩,he⟩
  change area H (projection H '' F) = 0
  rw [← hImage,hArea S hMeas (hInj.mono inter_subset_left)]
  exact measure_mono_null inter_subset_right (component_frontier_volume_zero Gamma cut c)

/-- The exact physical area comparison includes the original closed
intrinsic chamber. Its geodesic frontier adds zero area. -/
theorem componentCover_closed_area (QG : QuotientGeometrySpecification Gamma)
    (QH : QuotientGeometrySpecification (componentSurface Gamma cut c)) :
    Measure.map (componentCover Gamma cut c)
      ((area (componentSurface Gamma cut c)).restrict
        (projection (componentSurface Gamma cut c) '' componentClosure Gamma cut c)) =
        (area Gamma).restrict (projection Gamma '' componentRegion Gamma cut c) := by
  let H := componentSurface Gamma cut c
  let U := componentRegion Gamma cut c
  have hNull := component_frontier_quotient_area_zero Gamma cut c QH
  have hUnion : closure U = U ∪ frontier U := by
    ext x
    rw [frontier,(componentRegion_isOpen Gamma cut c).interior_eq,mem_union,mem_sdiff]
    exact ⟨fun h => by by_cases he : x ∈ U; exact Or.inl he; exact Or.inr ⟨h,he⟩,
      fun h => h.elim (fun hx => subset_closure hx) And.left⟩
  have hAE : (projection H '' closure U) =ᵐ[area H] projection H '' U := by
    have hA : ∀ᵐ x ∂area H, x ∉ projection H '' frontier U := by
      apply ae_iff.mpr
      change area H {x | ¬ x ∉ projection H '' frontier U} = 0
      rw [show {x | ¬ x ∉ projection H '' frontier U} = projection H '' frontier U by
        ext y
        simp]
      exact hNull
    filter_upwards [hA] with x hx
    rw [hUnion,Set.image_union]
    exact propext (or_iff_left hx)
  rw [show (area H).restrict (projection H '' componentClosure Gamma cut c) =
    (area H).restrict (projection H '' U) from Measure.restrict_congr_set hAE]
  exact componentCover_open_area Gamma cut c QG QH

end WP.V5.Local.CutNielsen
