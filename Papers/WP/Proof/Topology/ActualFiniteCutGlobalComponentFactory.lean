import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCompletion
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain OriginalBD IntrinsicBoundary RegionCompletion
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSurfaceEulerGeometry

variable (Δ : Subgroup SL(2, ℝ)) (F : Finset (Classes.Primitive Δ))

/-- The real complement in the original ambient quotient. -/
def complement : Set (OrbitSurface Δ) := (cutTrace Δ F)ᶜ

/-- Actual connected components, before any finite numbering or topological labels. -/
def Components := ConnectedComponents (complement Δ F)

theorem ambient_image_subset (z : ℍ) : ambientComponentImage Δ F z ⊆ complement Δ F := by
  rintro _ ⟨x, hx, rfl⟩
  exact cutComponent_subset Δ F z hx

theorem ambient_images_eq_of_meet (z w : ℍ) (hz : z ∈ cutOpen Δ F)
    (hm : (ambientComponentImage Δ F z ∩ ambientComponentImage Δ F w).Nonempty) :
    ambientComponentImage Δ F z = ambientComponentImage Δ F w := by
  obtain ⟨p, ⟨x, hx, hxp⟩, y, hy, hyp⟩ := hm
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp (hxp.trans hyp.symm)
  have hy' : y ∈ cutComponent Δ F (γ • z) := by
    rw [← image_cutComponent Δ F γ z hz]
    exact ⟨x, hx, hγ⟩
  have hU : (fun p : ℍ => γ • p) '' cutComponent Δ F z = cutComponent Δ F w := by
    rw [image_cutComponent Δ F γ z hz,
      cutComponent_eq_of_mem Δ F (γ • z) y hy', ← cutComponent_eq_of_mem Δ F w y hy]
  change OrbitSurface.projection Δ '' cutComponent Δ F z =
    OrbitSurface.projection Δ '' cutComponent Δ F w
  rw [← hU, image_image]
  exact Set.EqOn.image_eq fun x _ => (OrbitSurface.projection_smul Δ γ x).symm

def representative (v : Components Δ F) : complement Δ F :=
  Classical.choose (ConnectedComponents.surjective_coe v)

theorem representative_spec (v : Components Δ F) :
    ConnectedComponents.mk (representative Δ F v) = v :=
  Classical.choose_spec (ConnectedComponents.surjective_coe v)

def lift (v : Components Δ F) : ℍ :=
  Classical.choose (OrbitSurface.projection_surjective Δ (representative Δ F v).val)

theorem lift_project (v : Components Δ F) :
    OrbitSurface.projection Δ (lift Δ F v) = (representative Δ F v).val :=
  Classical.choose_spec (OrbitSurface.projection_surjective Δ (representative Δ F v).val)

theorem lift_mem (v : Components Δ F) : lift Δ F v ∈ cutOpen Δ F := by
  change OrbitSurface.projection Δ (lift Δ F v) ∉ cutTrace Δ F
  rw [lift_project]
  exact (representative Δ F v).property

theorem lift_component (v : Components Δ F) :
    ConnectedComponents.mk
      (⟨OrbitSurface.projection Δ (lift Δ F v), lift_mem Δ F v⟩ : complement Δ F) = v := by
  exact (congrArg ConnectedComponents.mk (Subtype.ext (lift_project Δ F v))).trans
    (representative_spec Δ F v)

def componentImage (v : Components Δ F) : Set (OrbitSurface Δ) :=
  ambientComponentImage Δ F (lift Δ F v)

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The open image of one lifted chamber is clopen inside the actual cut complement. -/
theorem relative_image_clopen (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    IsClopen ((Subtype.val : complement Δ F → OrbitSurface Δ) ⁻¹' ambientComponentImage Δ F z) := by
  refine ⟨?_, (ambientComponentImage_open Δ F z).preimage continuous_subtype_val⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨w, hw⟩ := OrbitSurface.projection_surjective Δ p.val
  have hwcut : w ∈ cutOpen Δ F := by
    change OrbitSurface.projection Δ w ∉ cutTrace Δ F
    rw [hw]
    exact p.property
  have hpw : p.val ∈ ambientComponentImage Δ F w := ⟨w, mem_cutComponent Δ F w hwcut, hw⟩
  apply Filter.mem_of_superset
    (((ambientComponentImage_open Δ F w).preimage continuous_subtype_val).mem_nhds hpw)
  intro q hq hqz
  have he := ambient_images_eq_of_meet Δ F z w hz ⟨q.val, hqz, hq⟩
  exact hp (he.symm ▸ hpw)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem relative_image_preconnected (z : ℍ) :
    IsPreconnected ((Subtype.val : complement Δ F → OrbitSurface Δ) ⁻¹'
      ambientComponentImage Δ F z) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [Subtype.image_preimage_coe, inter_eq_right.mpr (ambient_image_subset Δ F z)]
  exact isPreconnected_connectedComponentIn.image _
    (OrbitSurface.continuous_projection Δ).continuousOn

/-- Ambient component membership is proved from the actual clopen partition, not assumed. -/
theorem ambient_image_component (z : ℍ) (hz : z ∈ cutOpen Δ F) (p : complement Δ F) :
    p.val ∈ ambientComponentImage Δ F z ↔
      ConnectedComponents.mk p = ConnectedComponents.mk
        (⟨OrbitSurface.projection Δ z, hz⟩ : complement Δ F) := by
  have hp : (⟨OrbitSurface.projection Δ z, hz⟩ : complement Δ F) ∈
      (Subtype.val : complement Δ F → OrbitSurface Δ) ⁻¹' ambientComponentImage Δ F z :=
    ⟨z, mem_cutComponent Δ F z hz, rfl⟩
  have he := ((relative_image_preconnected Δ F z).subset_connectedComponent hp).antisymm
    ((relative_image_clopen Δ F z hz).connectedComponent_subset hp)
  change p ∈ (Subtype.val : complement Δ F → OrbitSurface Δ) ⁻¹'
    ambientComponentImage Δ F z ↔ _
  rw [he]
  exact ConnectedComponents.coe_eq_coe'.symm

theorem componentImage_iff (v : Components Δ F) (p : complement Δ F) :
    p.val ∈ componentImage Δ F v ↔ ConnectedComponents.mk p = v := by
  rw [componentImage, ambient_image_component Δ F _ (lift_mem Δ F v), lift_component]

theorem componentImages_disjoint :
    Pairwise (fun v w => Disjoint (componentImage Δ F v) (componentImage Δ F w)) := by
  intro v w hvw
  apply Set.disjoint_left.mpr
  intro p hpv hpw
  have hp : p ∈ complement Δ F := ambient_image_subset Δ F _ hpv
  exact hvw (((componentImage_iff Δ F v ⟨p, hp⟩).mp hpv).symm.trans
    ((componentImage_iff Δ F w ⟨p, hp⟩).mp hpw))

theorem componentImages_cover : (⋃ v, componentImage Δ F v) = complement Δ F := by
  ext p
  constructor
  · rintro hp
    obtain ⟨v, hv⟩ := mem_iUnion.mp hp
    exact ambient_image_subset Δ F _ hv
  · intro hp
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨p, hp⟩,
      (componentImage_iff Δ F _ ⟨p, hp⟩).mpr rfl⟩

theorem componentImage_open (v : Components Δ F) : IsOpen (componentImage Δ F v) :=
  ambientComponentImage_open Δ F (lift Δ F v)

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

def bordered (v : Components Δ F) : BorderedGeometry.{0, 0} :=
  borderedGeometry Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

def doubled (v : Components Δ F) : DoublingClassics (bordered Δ F hf hs hd v) :=
  doublingClassics Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

def cellular (v : Components Δ F) : FiniteSurfaceCWModel (bordered Δ F hf hs hd v) :=
  CWCount.finiteSurfaceCWModel Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

theorem cellularEuler (v : Components Δ F) :
    SurfaceCellularEulerClassics (bordered Δ F hf hs hd v) :=
  CWCount.surfaceCellularEulerClassics Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

/-- All actual ambient components receive the already constructed original intrinsic piece. -/
def piece (v : Components Δ F) : IntrinsicPiece SΔ :=
  intrinsicPiece Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

theorem region (v : Components Δ F) : IntrinsicRegionData SΔ (piece Δ F hf hs hd v) :=
  intrinsicRegionData Δ F (lift Δ F v) (lift_mem Δ F v) hs hd hf

theorem boundaryData (v : Components Δ F) :
    WP.External.ShortIntrinsicBoundaryGeometry.IntrinsicBoundaryData SΔ (piece Δ F hf hs hd v) :=
  intrinsicBoundaryData Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd

theorem piece_image (v : Components Δ F) :
    (piece Δ F hf hs hd v).point '' intrinsicInterior (piece Δ F hf hs hd v).model =
      {p | ∃ hp : p ∈ complement Δ F, ConnectedComponents.mk ⟨p, hp⟩ = v} := by
  change closedPieceAmbientMap Δ F (lift Δ F v) ''
    intrinsicInterior (borderedGeometry Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd) = _
  rw [ambient_image_interior]
  ext p
  constructor
  · intro hp
    exact ⟨ambient_image_subset Δ F _ hp, (componentImage_iff Δ F v _).mp hp⟩
  · rintro ⟨hp, hv⟩
    exact (componentImage_iff Δ F v ⟨p, hp⟩).mpr hv

theorem piece_fields (v : Components Δ F) :
    (piece Δ F hf hs hd v).model = bordered Δ F hf hs hd v ∧
      (piece Δ F hf hs hd v).double = doubled Δ F hf hs hd v ∧
      (piece Δ F hf hs hd v).point = closedPieceAmbientMap Δ F (lift Δ F v) ∧
      (piece Δ F hf hs hd v).primitiveProjection =
        ambientPrimitiveImage Δ F (lift Δ F v) (lift_mem Δ F v) hs hd ∧
      (cellular Δ F hf hs hd v).Carrier =
        finiteCutCompactCore Δ F (lift Δ F v) (lift_mem Δ F v) ∧
      (bordered Δ F hf hs hd v).genus =
        geometricGenus Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

include hf hs hd in
/-- The true geometric Gauss--Bonnet lower bound is used only to prove component finiteness. -/
theorem component_area_lower (v : Components Δ F) :
    ENNReal.ofReal (2 * Real.pi) ≤ OrbitSurface.area Δ (componentImage Δ F v) := by
  have ha := canonical_area_interior Δ F (lift Δ F v) (lift_mem Δ F v)
  change ENNReal.ofReal (2 * Real.pi) ≤
    OrbitSurface.area Δ (ambientComponentImage Δ F (lift Δ F v))
  rw [ha]
  change ENNReal.ofReal (2 * Real.pi) ≤ (bordered Δ F hf hs hd v).surface.area univ
  rw [(bordered Δ F hf hs hd v).gauss_bonnet]
  apply ENNReal.ofReal_le_ofReal
  have hn : (1 : ℝ) ≤ ((bordered Δ F hf hs hd v).negativeEuler : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr
      (CWCount.original_negativeEuler_pos Δ F (lift Δ F v) (lift_mem Δ F v) hf hs hd)
  nlinarith [Real.pi_pos]

include hf hs hd in
/-- Finiteness concerns the true ambient connected components, with no supplied finite labels. -/
theorem finite_components : Finite (Components Δ F) := by
  have hpos : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
  have hμ : OrbitSurface.area Δ (⋃ v, componentImage Δ F v) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (lt_top_iff_ne_top.mpr hf)).ne
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion (OrbitSurface.area Δ) hpos
    (fun v => (componentImage_open Δ F v).measurableSet) (componentImages_disjoint Δ F) hμ
  have he : {v : Components Δ F | ENNReal.ofReal (2 * Real.pi) ≤
      OrbitSurface.area Δ (componentImage Δ F v)} = univ :=
    eq_univ_of_forall (component_area_lower Δ F hf hs hd)
  rw [he] at hfin
  exact Set.finite_univ_iff.mp hfin

include hf hs hd in
def componentIndex : Components Δ F ≃ Fin (Nat.card (Components Δ F)) := by
  letI := finite_components Δ F hf hs hd
  letI := Fintype.ofFinite (Components Δ F)
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
