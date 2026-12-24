import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeModelsClosedEmbedding
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts
import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture
import Papers.WP.Proof.Topology.PlanarPolarCylinder
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The exact closed relative models imply the original weak ordinary
models. The actual ambient plane charts detect that any physical boundary
point of an exterior must belong to the physical annulus endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.V5.Stage1.CollarInjectivity
open WP.V5.Stage1.SubsurfaceCandidate

private def regionHomeomorph {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {V : Set X} (e : Z ≃ₜ closure V) (S : Set Z)
    (h : (fun a => (e a).val) '' S = V) : S ≃ₜ V :=
  ((IsEmbedding.subtypeVal.comp e.isEmbedding).homeomorphImage S).trans (Homeomorph.setCongr h)

private def positiveProdHomeomorph {Y : Type} [TopologicalSpace Y] (S : Set Y) :
    {p : LoopCircle × Y // p.2 ∈ S} ≃ₜ (LoopCircle × S) where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def positiveIntervalHomeomorph : Ioi (0 : I) ≃ₜ Ioc (0 : ℝ) 1 where
  toFun a := ⟨a.val.val,a.property,a.val.property.2⟩
  invFun a := ⟨⟨a.val,a.property.1.le,a.property.2⟩,a.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def positiveRayHomeomorph : Ioi (⟨0,by simp⟩ : Ici (0 : ℝ)) ≃ₜ Ioi (0 : ℝ) where
  toFun a := ⟨a.val.val,a.property⟩
  invFun a := ⟨⟨a.val,le_of_lt (show 0 < a.val from a.property)⟩,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The interior of the exact relative disk is the original ordinary
plane component. -/
theorem relativeDisk_ordinary_plane {X : Type} [TopologicalSpace X] {V A : Set X}
    (h : RelativeDisk V A) : Nonempty (V ≃ₜ (ℝ × ℝ)) := by
  obtain ⟨e,he,_⟩ := h
  let S : Set ClosedDisk := {z | dist z.val 0 < 1}
  have hS : (Subtype.val : ClosedDisk → ℂ) '' S = ball (0 : ℂ) 1 := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,ball_subset_closedBall hp⟩,hp,rfl⟩
  let F := (IsEmbedding.subtypeVal.homeomorphImage S).trans (Homeomorph.setCongr hS)
  exact ⟨(regionHomeomorph e S he).symm.trans
    (F.trans ((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1).symm.trans Complex.equivRealProdCLM.toHomeomorph))⟩

/-- The actual physical annulus region retains its original half-closed
cylinder representation. -/
theorem relativeBoundaryAnnulus_ordinary_halfCylinder {X : Type} [TopologicalSpace X]
    {V A B : Set X} (h : RelativeBoundaryAnnulus V A B) : Nonempty (V ≃ₜ (LoopCircle × Ici (0 : ℝ))) := by
  obtain ⟨e,he,_,_⟩ := h
  let F : Ioi (0 : I) ≃ₜ Ici (0 : ℝ) := positiveIntervalHomeomorph.trans
    WP.Topology.PlanarPolarCylinder.cylinderRadius.symm
  exact ⟨(regionHomeomorph e _ he).symm.trans
    ((positiveProdHomeomorph (Ioi (0 : I))).trans ((Homeomorph.refl _).prodCongr F))⟩

/-- The genuine open cusp region with its zero attachment deleted is the
original open cylinder. -/
theorem relativeCusp_ordinary_cylinder {X : Type} [TopologicalSpace X]
    {V A : Set X} (h : RelativeCusp V A) : Nonempty (V ≃ₜ (LoopCircle × ℝ)) := by
  obtain ⟨e,he,_⟩ := h
  let F := positiveRayHomeomorph.trans exponentialRadius.symm
  exact ⟨(regionHomeomorph e _ he).symm.trans
    ((positiveProdHomeomorph (Ioi (⟨0,by simp⟩ : Ici (0 : ℝ)))).trans ((Homeomorph.refl _).prodCongr F))⟩

/-- A whole open ordinary disk or cylinder component never meets the
physical frontier of the actual original convex quotient. -/
theorem physical_points_avoid_open_charted_region
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    (V : Set (Space Γ C)) (E : V ≃ₜ Y) : Disjoint V (physicalBoundary Γ C) := by
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  let f (x : Y) : OrbitSurface Γ := (E.symm x).val.val
  have hf : Continuous f := continuous_subtype_val.comp (continuous_subtype_val.comp E.symm.continuous)
  have hi : Injective f := Subtype.val_injective.comp (Subtype.val_injective.comp E.symm.injective)
  have hO : IsOpen (range f) := by
    simpa only [image_univ] using charted_isOpenMap f hf hi univ isOpen_univ
  apply disjoint_left.mpr
  intro x hx hp
  have hxR : x.val ∈ range f := ⟨E ⟨x,hx⟩,congrArg (fun a : V => a.val.val) (E.symm_apply_apply _)⟩
  have hSub : range f ⊆ imageDomain Γ C := by
    rintro _ ⟨q,rfl⟩
    exact (E.symm q).val.property
  exact hp.2 (interior_maximal hSub hO hxR)

/-- The exact retained physical endpoint is the whole intersection of
the annulus region with the original physical frontier. -/
theorem relativeAnnulus_physical_intersection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) {V A B : Set (Space Γ C)} (hB : B ⊆ physicalBoundary Γ C)
    (h : RelativeBoundaryAnnulus V A B) : V ∩ physicalBoundary Γ C = B := by
  obtain ⟨E,hE,_,hPhys⟩ := h
  let : ChartedSpace ℝ LoopCircle := loopCircleCharts
  let : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  let : ChartedSpace ℝ (Ioo (0 : ℝ) 1) :=
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × Ioo (0 : ℝ) 1) :=
    prodChartedSpace ℝ LoopCircle ℝ (Ioo (0 : ℝ) 1)
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  let r (t : Ioo (0 : ℝ) 1) : I := ⟨t.val,t.property.1.le,t.property.2.le⟩
  let f (p : LoopCircle × Ioo (0 : ℝ) 1) : OrbitSurface Γ := (E (p.1,r p.2)).val.val
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := continuous_subtype_val.comp (continuous_subtype_val.comp
    (E.continuous.comp (continuous_fst.prodMk (hr.comp continuous_snd))))
  have hi : Injective f := by
    intro a b he
    have hEq := E.injective (Subtype.ext (Subtype.ext he))
    exact Prod.ext (congrArg (fun p : LoopCircle × I => p.1) hEq)
      (Subtype.ext (congrArg (fun p : LoopCircle × I => p.2.val) hEq))
  have hO : IsOpen (range f) := by
    simpa only [image_univ] using charted_isOpenMap f hf hi univ isOpen_univ
  have hSub : range f ⊆ imageDomain Γ C := by rintro _ ⟨a,rfl⟩; exact (E (a.1,r a.2)).val.property
  apply le_antisymm _ (subset_inter ?_ hB)
  · intro a ha
    by_contra hNot
    have haV := ha.1
    rw [←hE] at haV
    obtain ⟨⟨s,t⟩,ht,he⟩ := haV
    have ht₁ : t.val < 1 := by
      apply lt_of_le_of_ne t.property.2
      intro h
      exact hNot (hPhys ▸ (show a ∈ range (fun u => (E (u,1)).val) from
        ⟨s, (show t = 1 from Subtype.ext h) ▸ he⟩))
    have haR : a.val ∈ range f := ⟨(s,⟨t.val,ht,ht₁⟩),congrArg Subtype.val he⟩
    exact ha.2.2 (interior_maximal hSub hO haR)
  · intro a ha
    have ha' : a ∈ range (fun s => (E (s,1)).val) := hPhys.symm ▸ ha
    obtain ⟨s,rfl⟩ := ha'
    exact (le_of_eq hE) ⟨(s,1),by norm_num,rfl⟩

end WP.V5.Stage1.SupportRelativeCandidate
