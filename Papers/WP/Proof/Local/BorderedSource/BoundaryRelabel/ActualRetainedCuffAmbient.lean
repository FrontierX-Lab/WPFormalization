import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetainedActualPants
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalComponentFactory
import Mathlib.Topology.LocalAtTarget

/-! A single retained physical boundary circle projects to the entire
original primitive cuff on its original period quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.RegionCompletion FiniteCut.GlobalFactory
open WP.External.ShortFillingGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => ConvexDomain.boundary Γ C
local notation "V" => ConnectedComponents S
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "π" => closedPieceAmbientMap Δ F z
local notation "Ω" => ambientComponentImage Δ F z

/-- The original primitive class carried by this actual boundary component. -/
def actualBoundaryCuffClass (v : V) : Classes.Primitive Δ :=
  (boundaryComponentLift Δ F hs hd z hz v).val.1.val

theorem actualBoundaryCuffClass_mem (v : V) : actualBoundaryCuffClass Δ F z hz hs hd v ∈ F :=
  (boundaryComponentLift Δ F hs hd z hz v).val.1.property

/-- Points of one actual physical boundary circle as a subset of the
original closed quotient piece. -/
def actualPhysicalCuffPoints (v : V) : Set (Space Γ C) :=
  {p | ∃ hp : p ∈ S, ConnectedComponents.mk (⟨p,hp⟩ : S) = v}

local notation "cuff" => actualBoundaryCuffClass Δ F z hz hs hd
local notation "circle" => actualPhysicalCuffPoints Δ F z
local notation "period" => physicalPeriod Δ F hs hd z hz

private abbrev actualBoundaryParameter (v : V) (x : AddCircle (period v)) : Space Γ C :=
  (physicalCircleSumMap Δ F hs hd z hz ⟨v,x⟩).val

private theorem actualBoundaryParameter_projection (v : V) (t : ℝ) :
    π (actualBoundaryParameter Δ F z hz hs hd v (t : AddCircle (period v))) =
      OrbitSurface.projection Δ ((Classes.representative Δ (cuff v)).axis t) := by
  change ambientMap Δ F z (physicalCircle Δ F hs hd z hz v (t : AddCircle (period v))).val.val.val = _
  rw [physicalCircle_parameter,ambientMap_project]
  change OrbitSurface.projection Δ ((boundaryComponentLift Δ F hs hd z hz v).val.2 •
    (Classes.representative Δ (cuff v)).axis t) = _
  exact OrbitSurface.projection_smul Δ _ _

private theorem mem_actualPhysicalCuffPoints_iff_parameter (v : V) (p : Space Γ C) :
    p ∈ circle v ↔ ∃ x : AddCircle (period v), actualBoundaryParameter Δ F z hz hs hd v x = p := by
  constructor
  · rintro ⟨hp,hv⟩
    obtain ⟨⟨k,t⟩,ht⟩ := (physicalCircleSum Δ F hs hd z hz).surjective ⟨p,hp⟩
    rw [physicalCircleSum_forward] at ht
    have hk := (physicalCircleSumMap_component Δ F hs hd z hz ⟨k,t⟩).symm
    rw [ht,hv] at hk
    change k = v at hk
    subst k
    exact ⟨t,congrArg Subtype.val ht⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(physicalCircleSumMap Δ F hs hd z hz ⟨v,t⟩).property,
      physicalCircleSumMap_component Δ F hs hd z hz ⟨v,t⟩⟩

/-- The entire actual physical component projects to its entire native
primitive trace and has no other image points. -/
theorem actual_physical_cuff_image (v : V) :
    π '' circle v = Classes.trace Δ (cuff v) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,rfl⟩ := (mem_actualPhysicalCuffPoints_iff_parameter Δ F z hz hs hd v p).mp hp
    let : Fact (0 < period v) := ⟨physicalPeriod_pos Δ F hs hd z hz v⟩
    obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico u
    exact ⟨_,mem_range_self t,(actualBoundaryParameter_projection Δ F z hz hs hd v t).symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    let p := actualBoundaryParameter Δ F z hz hs hd v (t : AddCircle (period v))
    exact ⟨p,(mem_actualPhysicalCuffPoints_iff_parameter Δ F z hz hs hd v p).mpr ⟨_,rfl⟩,
      actualBoundaryParameter_projection Δ F z hz hs hd v t⟩

include hz hs hd in
/-- One leaf of the original signed boundary catalogue has exactly the
primitive period, so its projected circle is genuinely embedded. -/
theorem actual_physical_cuff_projection_injOn (v : V) : InjOn π (circle v) := by
  intro p hp q hq he
  obtain ⟨x,rfl⟩ := (mem_actualPhysicalCuffPoints_iff_parameter Δ F z hz hs hd v p).mp hp
  obtain ⟨y,rfl⟩ := (mem_actualPhysicalCuffPoints_iff_parameter Δ F z hz hs hd v q).mp hq
  let : Fact (0 < period v) := ⟨physicalPeriod_pos Δ F hs hd z hz v⟩
  obtain ⟨s,hs',rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t,ht',rfl⟩ := AddCircle.eq_coe_Ico y
  rw [actualBoundaryParameter_projection,actualBoundaryParameter_projection] at he
  have hx := hs (cuff v) (actualBoundaryCuffClass_mem Δ F z hz hs hd v) hs' ht' he
  rw [hx]

private theorem intrinsicInterior_iff_no_physical_cuff (p : Space Γ C) :
    p ∈ intrinsicInterior B ↔ p ∉ S := by
  have hImage : OrbitSurface.projection Γ '' interior C = interior (imageDomain Γ C) := by
    rw [← preimage_interior Γ C (pieceDomain_invariant Δ F z),
      (OrbitSurface.projection_surjective Γ).image_preimage]
  rw [IntrinsicBoundary.mem_intrinsicInterior]
  change p.val ∈ OrbitSurface.projection Γ '' cutComponent Δ F z ↔ _
  rw [← pieceDomain_interior_eq_component Δ F z hz,hImage]
  change p.val ∈ interior (imageDomain Γ C) ↔ p.val ∉ frontier (imageDomain Γ C)
  exact ⟨fun hp h => h.2 hp,fun h => by
    by_contra hp
    exact h ⟨subset_closure p.property,hp⟩⟩

include hf in
/-- If a coarse open region keeps only one actual original cuff of
this piece, its closed shore is the original intrinsic retained pants
with its induced topology and its literal ambient point map. -/
theorem actual_retained_piece_ambient_homeomorph (v : V) (W : Set (OrbitSurface Δ))
    (hInt : Ω ⊆ W) (hCuff : Classes.trace Δ (cuff v) ⊆ W)
    (hOther : ∀ u : V, u ≠ v → Disjoint (Classes.trace Δ (cuff u)) W) :
    ∃ e : actualRetainedPantsSet Δ F z v ≃ₜ (Subtype.val ⁻¹' closure Ω : Set W),
      ∀ p, (e p).val.val = π p.val := by
  have hOn (p : Space Γ C) : p ∈ actualRetainedPantsSet Δ F z v ↔ π p ∈ W := by
    by_cases hp : p ∈ S
    · let u := ConnectedComponents.mk (⟨p,hp⟩ : S)
      have hpC : p ∈ circle u := ⟨hp,rfl⟩
      have hpTrace : π p ∈ Classes.trace Δ (cuff u) :=
        actual_physical_cuff_image Δ F z hz hs hd u ▸ mem_image_of_mem π hpC
      constructor
      · intro h
        exact hCuff ((h hp : u = v) ▸ hpTrace)
      · intro h hp'
        by_contra hNe
        exact Set.disjoint_left.mp (hOther u hNe) hpTrace h
    · have hInterior := (intrinsicInterior_iff_no_physical_cuff Δ F z hz hf hs hd p).mpr hp
      have hΩ : π p ∈ Ω := (IntrinsicBoundary.ambient_image_interior Δ F z hz hf hs hd) ▸
        mem_image_of_mem π hInterior
      exact ⟨fun _ => hInt hΩ,fun _ h => (hp h).elim⟩
  let R := actualRetainedPantsSet Δ F z v
  let E := W.restrictPreimage π
  have hProper : IsProperMap E := (ambient_proper Δ F z hz hs hd).restrictPreimage W
  have hInj : InjOn π R := by
    have hInner {p : Space Γ C} (hp : p ∉ S) : π p ∈ Ω :=
      (IntrinsicBoundary.ambient_image_interior Δ F z hz hf hs hd) ▸ mem_image_of_mem π
        ((intrinsicInterior_iff_no_physical_cuff Δ F z hz hf hs hd p).mpr hp)
    have hOuter {p : Space Γ C} (hp : p ∈ S) (hpR : p ∈ R) : π p ∉ Ω := by
      have hpC : p ∈ circle v := ⟨hp,hpR hp⟩
      have hpT : π p ∈ Classes.trace Δ (cuff v) :=
        actual_physical_cuff_image Δ F z hz hs hd v ▸ mem_image_of_mem π hpC
      exact fun h => (ambient_image_subset Δ F z h)
        ⟨cuff v,actualBoundaryCuffClass_mem Δ F z hz hs hd v,hpT⟩
    intro p hp q hq he
    by_cases hpB : p ∈ S <;> by_cases hqB : q ∈ S
    · exact actual_physical_cuff_projection_injOn Δ F z hz hs hd v
        ⟨hpB,hp hpB⟩ ⟨hqB,hq hqB⟩ he
    · exact (hOuter hpB hp (he.symm ▸ hInner hqB)).elim
    · exact (hOuter hqB hq (he ▸ hInner hpB)).elim
    · exact IntrinsicBoundary.ambient_interior_injective Δ F z hz hf hs hd
        ((intrinsicInterior_iff_no_physical_cuff Δ F z hz hf hs hd p).mpr hpB)
        ((intrinsicInterior_iff_no_physical_cuff Δ F z hz hf hs hd q).mpr hqB) he
  have hEInj : Injective E := by
    intro p q he
    exact Subtype.ext (hInj ((hOn p.val).mpr p.property) ((hOn q.val).mpr q.property)
      (congrArg Subtype.val he))
  have hEE : IsEmbedding E :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hProper.continuous hEInj hProper.isClosedMap).isEmbedding
  have hImage : range E = (Subtype.val ⁻¹' closure Ω : Set W) := by
    have hClosed : range π = closure Ω :=
      (closedPieceAmbientMap_range Δ F z).trans (closure_ambientComponentImage Δ F z hz hs hd).symm
    rw [← hClosed]
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,rfl⟩
    · rintro ⟨p,hp⟩
      have hpW : p ∈ π ⁻¹' W := by change π p ∈ W; rw [hp]; exact q.property
      exact ⟨⟨p,hpW⟩,Subtype.ext hp⟩
  let hR : R = π ⁻¹' W := Set.ext hOn
  let e := (Homeomorph.setCongr hR).trans (hEE.toHomeomorph.trans (Homeomorph.setCongr hImage))
  exact ⟨e,fun _ => rfl⟩

include hf in
/-- On the retained intrinsic piece, meeting the original ambient cuff
is exactly the physical boundary condition. -/
theorem actual_retained_piece_boundary_iff_cuff (v : V)
    (p : actualRetainedPantsSet Δ F z v) :
    p.val ∈ S ↔ π p.val ∈ Classes.trace Δ (cuff v) := by
  constructor
  · intro hp
    have hpC : p.val ∈ circle v := ⟨hp,p.property hp⟩
    exact actual_physical_cuff_image Δ F z hz hs hd v ▸ mem_image_of_mem π hpC
  · intro hp
    by_contra hP
    have hInt := (intrinsicInterior_iff_no_physical_cuff Δ F z hz hf hs hd p.val).mpr hP
    have hImage : π p.val ∈ Ω :=
      (IntrinsicBoundary.ambient_image_interior Δ F z hz hf hs hd) ▸ mem_image_of_mem π hInt
    exact (ambient_image_subset Δ F z hImage)
      ⟨cuff v,actualBoundaryCuffClass_mem Δ F z hz hs hd v,hp⟩

#print axioms actual_physical_cuff_image
#print axioms actual_physical_cuff_projection_injOn
#print axioms actual_retained_piece_ambient_homeomorph
#print axioms actual_retained_piece_boundary_iff_cuff

end WP.V5.BoundaryRelabelProposal
