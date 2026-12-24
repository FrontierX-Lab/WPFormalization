import Papers.WP.Proof.Local.BorderedSource.CoreExteriorWaist
import Papers.WP.Proof.Critical.PantsClusterDomain

/-! On the original one-cuff cap the nonroot shore on the full marked
quotient stays in the core. Its full surface area is the actual cap area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (BoundaryRealization curveParam intrinsicInterior intrinsicBoundary)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.CoreMarking (coreDomain_smul)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)
open WP.Critical.PantsCluster (intrinsic_interior_disjoint_boundary)

universe u v

/-- An actual lift of the inherited cuff puts the whole physical
frontier on the root side. The opposite complement has the measured
area of the original bounded surface. -/
theorem actual_one_cuff_away_area_and_frontier {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    let root := curveParam B (R.curve j) 0
    ∃ (x : ℍ) (hx : x ∈ coreDomain Γ.val.group),
      C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = root ∧
      projection Γ x ∉ W ∧
      (∀ z ∈ frontier (coreDomain Γ.val.group), projection Γ z ∈ waistOpenSide Γ (a.deck : PSL2) x) ∧
      B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root) =
        area Γ (Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x) := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let W := projection Γ '' axisSet (a.deck : PSL2)
  let root := curveParam B (R.curve j) 0
  let : Subsingleton (Fin B.boundaries) := by rw [hb]; infer_instance
  have hOnly : B.curves.trace (R.curve j) = intrinsicBoundary B := by
    rw [←R.cover]
    ext z
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨j,h⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rwa [Subsingleton.elim i j] at hi
  have hSep : Disjoint (B.curves.trace γ) (B.curves.trace (R.curve j)) :=
    (intrinsic_interior_disjoint_boundary B).mono hInt hOnly.subset
  have hRoot : root ∈ B.curves.trace (R.curve j) := mem_image_of_mem _ (mem_range_self 0)
  obtain ⟨x,hx,hRead,hArea⟩ :=
    native_rooted_waist_area_core_restriction l C γ root
      (fun h => Set.disjoint_left.mp hSep h hRoot)
  let m (δ : B.curves.Primitive) := C.markedAxisEquiv.symm (B.curves.representative δ)
  let T (δ : B.curves.Primitive) := range (markedAxisCorePoint (m δ))
  have hTrace (δ : B.curves.Primitive) : B.curves.trace δ = C.point '' T δ := by
    have hClass : B.curves.classOf (C.markedAxisEquiv (m δ)) = δ :=
      (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
        (B.curves.class_representative δ)
    have h := (C.marked_axis_class_length_trace B.curves (m δ)).2
    rwa [hClass] at h
  have hProj (δ : B.curves.Primitive) : Subtype.val '' T δ =
      projection Γ '' axisSet ((m δ).deck : PSL2) := by
    let b := m δ
    change Subtype.val '' range (markedAxisCorePoint b) = projection Γ '' axisSet (b.deck : PSL2)
    rw [axisSet_eq_range _ _ b.isometry _ b.period_pos b.translates,←range_comp,←range_comp]
    rfl
  let V := Subtype.val '' T (R.curve j)
  have hIn (p : CorePoint Γ) (hp : C.point p ∈ B.curves.trace (R.curve j)) : p.val ∈ V := by
    rw [hTrace] at hp
    exact mem_image_of_mem _ (C.point.injective.mem_set_image.mp hp)
  have hX : projection Γ x ∈ V := hIn ⟨projection Γ x,⟨x,hx,rfl⟩⟩ (hRead.symm ▸ hRoot)
  have hConnected : IsPreconnected V := by
    dsimp only [V]
    rw [hProj,axisSet_eq_range _ _ (m (R.curve j)).isometry _
      (m (R.curve j)).period_pos (m (R.curve j)).translates,←range_comp]
    exact isPreconnected_range ((continuous_projection Γ).comp (m (R.curve j)).isometry.continuous)
  have hAvoid : V ⊆ Wᶜ := by
    rintro _ ⟨p,hp,rfl⟩ hpW
    have hW : W = Subtype.val '' T γ := (hProj γ).symm
    rw [hW] at hpW
    have hCut := Subtype.val_injective.mem_set_image.mp hpW
    apply Set.disjoint_left.mp hSep
    · rw [hTrace]
      exact mem_image_of_mem _ hCut
    · rw [hTrace]
      exact mem_image_of_mem _ hp
  have hFront (z : ℍ) (hz : z ∈ frontier (coreDomain Γ.val.group)) :
      projection Γ z ∈ waistOpenSide Γ (a.deck : PSL2) x := by
    have hzD := (coreDomain_closed Γ.val.group).closure_subset (frontier_subset_closure hz)
    have hNative : C.point ⟨projection Γ z,⟨z,hzD,rfl⟩⟩ ∈ intrinsicBoundary B := by
      rw [C.point_projection z hzD]
      have hFront' : C.coordinate • z ∈ frontier B.surface.domain := by
        let e : ℍ ≃ₜ ℍ := Homeomorph.smul C.coordinate
        rw [C.domain_eq]
        change e z ∈ frontier (e '' coreDomain Γ.val.group)
        rw [←e.image_frontier]
        exact mem_image_of_mem _ hz
      exact mem_image_of_mem _ hFront'
    rw [←hOnly] at hNative
    exact (hConnected.subset_connectedComponentIn hX hAvoid)
      (hIn ⟨projection Γ z,⟨z,hzD,rfl⟩⟩ hNative)
  have hSub := waist_complement_away_subset_core Γ a x hFront
  refine ⟨x,hx,hRead,hAvoid hX,hFront,hArea.trans ?_⟩
  rw [Measure.restrict_apply' C.core_measurable, inter_eq_left.mpr hSub]

/-- The physical area off the inherited single cuff is the full marked
away-side area. All omitted funnel points are on the inherited root side. -/
theorem actual_one_cuff_away_area_eq_full_marked {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    let root := curveParam B (R.curve j) 0
    ∃ (x : ℍ) (hx : x ∈ coreDomain Γ.val.group),
      C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = root ∧
      B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root) =
        area Γ (Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x) := by
  obtain ⟨x,hx,hRead,_,_,hArea⟩ :=
    actual_one_cuff_away_area_and_frontier l C R hb j γ hInt
  exact ⟨x,hx,hRead,hArea⟩

/-- For the same marked cut and inherited root, every lift of the actual
opposite shore lies strictly inside the original core. -/
theorem away_projective_preimage_subset_marked_interior
    (Γ : SurfaceGroup) (a : PSLAxis Γ) (x : ℍ)
    (hFrontier : ∀ z ∈ frontier (coreDomain Γ.val.group),
      projection Γ z ∈ waistOpenSide Γ (a.deck : PSL2) x) :
    projection Γ ⁻¹' ((projection Γ '' axisSet (a.deck : PSL2))ᶜ \
      waistOpenSide Γ (a.deck : PSL2) x) ⊆ interior (coreDomain Γ.val.group) := by
  intro z hz
  have hzD : z ∈ coreDomain Γ.val.group := by
    obtain ⟨w,hw,hwz⟩ := waist_complement_away_subset_core Γ a x hFrontier hz
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ w z).mp hwz
    change (g : PSL2) • w = z at hg
    rw [←hg,←coreDomain_smul Γ g]
    exact mem_image_of_mem _ hw
  exact (mem_interior_iff_notMem_frontier hzD).mpr (fun h => hz.2 (hFrontier z h))

end WP.V5.Local.BorderedSource
