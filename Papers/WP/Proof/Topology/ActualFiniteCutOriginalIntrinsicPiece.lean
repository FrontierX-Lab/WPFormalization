import Papers.WP.Proof.Topology.ActualFiniteCutAmbientPrimitiveProjection
import Papers.WP.Proof.External.ShortIntrinsicBoundaryGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary

open PrimitiveAxisBridge ConvexDomain Axial Axial.Periods FreeLoops OriginalBD
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf
local notation "R" => boundaryRealization Δ F z hz hf hs hd
local notation "Φ" => ambientPrimitiveImage Δ F z hz hs hd

theorem mem_intrinsicInterior (p : (Q).Point) :
    p ∈ intrinsicInterior B ↔ p.val ∈ componentOrbitImage Δ F z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((Q).project x).val ∈ componentOrbitImage Δ F z
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x (interior_subset hx)]
    exact ⟨x, (pieceDomain_interior_eq_component Δ F z hz) ▸ hx, rfl⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨x, (pieceDomain_interior_eq_component Δ F z hz).symm ▸ hx, ?_⟩
    apply Subtype.ext
    change ((Q).project x).val = p.val
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x
      (component_subset_interior_domain Δ F z hx |> interior_subset)]
    exact he

theorem intrinsicInterior_values :
    Subtype.val '' intrinsicInterior B = componentOrbitImage Δ F z := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_intrinsicInterior Δ F z hz hf hs hd p).mp hp
  · intro hq
    have hqC : q ∈ imageDomain Γ C := by
      obtain ⟨x, hx, rfl⟩ := hq
      exact ⟨x, interior_subset (component_subset_interior_domain Δ F z hx), rfl⟩
    let p : (Q).Point := ⟨q, hqC⟩
    exact ⟨p, (mem_intrinsicInterior Δ F z hz hf hs hd p).mpr hq, rfl⟩

theorem ambient_image_interior :
    closedPieceAmbientMap Δ F z '' intrinsicInterior B = ambientComponentImage Δ F z := by
  calc
    _ = ambientMap Δ F z '' (Subtype.val '' intrinsicInterior B) :=
      (Set.image_image (ambientMap Δ F z)
        (Subtype.val : (Q).Point → OrbitSurface Γ) (intrinsicInterior B)).symm
    _ = ambientMap Δ F z '' componentOrbitImage Δ F z :=
      congrArg (fun S => ambientMap Δ F z '' S) (intrinsicInterior_values Δ F z hz hf hs hd)
    _ = _ := ambientMap_image_component Δ F z

/-- The same ambient point map is isometric locally even at the physical boundary. -/
theorem ambient_local_isometry (p : (Q).Point) :
    ∃ r : ℝ, 0 < r ∧ WP.External.HyperbolicPacking.IsometryOn
      (closedPieceAmbientMap Δ F z) (ball p r) := by
  obtain ⟨r, hr, hi⟩ := ambientMap_local_isometry Δ F z p.val
  exact ⟨r, hr, fun q hq s hs' => hi.dist_eq ⟨q.val, hq⟩ ⟨s.val, hs'⟩⟩

theorem ambient_interior_injective :
    InjOn (closedPieceAmbientMap Δ F z) (intrinsicInterior B) := by
  intro p hp q hq he
  let p' : componentOrbitImage Δ F z :=
    ⟨p.val, (mem_intrinsicInterior Δ F z hz hf hs hd p).mp hp⟩
  let q' : componentOrbitImage Δ F z :=
    ⟨q.val, (mem_intrinsicInterior Δ F z hz hf hs hd q).mp hq⟩
  have h' : componentMap Δ F z p' = componentMap Δ F z q' := Subtype.ext he
  have hval : p.val = q.val :=
    congrArg (fun r : componentOrbitImage Δ F z => r.val) ((componentMap_bijective Δ F z).1 h')
  exact Subtype.ext hval

/-- A translated ambient primitive lying in the actual open component is an intrinsic primitive. -/
def liftInteriorAxis (c : Classes.Primitive Δ) (δ : Δ)
    (hU : range (cutLiftAxis Δ c δ) ⊆ cutComponent Δ F z) :
    PrimitiveAxis (DeckGroup Γ) univ := by
  have hg : (cutLiftGenerator Δ c δ : SL(2, ℝ)) ∈ Γ := by
    apply Subgroup.mem_map.mpr
    refine ⟨cutLiftGenerator Δ c δ, ?_, rfl⟩
    apply mem_pieceStabilizer_of_point Δ F z _ (cutLiftAxis Δ c δ 0)
      (hU (mem_range_self 0))
    change (cutLiftGenerator Δ c δ : SL(2, ℝ)) • cutLiftAxis Δ c δ 0 ∈ cutComponent Δ F z
    rw [cutLiftGenerator_translates]
    exact hU (mem_range_self _)
  refine { deck := deckEquiv Γ ⟨cutLiftGenerator Δ c δ, hg⟩
           axis := cutLiftAxis Δ c δ
           isometry := cutLiftAxis_isometry Δ c δ
           period := Classes.length Δ c
           period_pos := Classes.length_pos Δ c
           translates := ?_
           in_domain := fun _ => mem_univ _
           primitive := ?_ }
  · intro t
    rw [deckEquiv_apply]
    exact cutLiftGenerator_translates Δ c δ t
  · intro η m hm he
    have hh := congrArg (deckEquiv Γ).symm he
    simp only [map_pow, MulEquiv.symm_apply_apply] at hh
    let ηΔ : Δ := ⟨(deckEquiv Γ).symm η,
      pieceGroup_le Δ F z ((deckEquiv Γ).symm η).property⟩
    apply cutLiftGenerator_primitive Δ c δ ηΔ m hm
    exact Subtype.ext (congrArg (fun g : Γ => (g : SL(2, ℝ))) hh)

/-- Containment in the actual open image is lifted using connected components upstairs. -/
theorem lift_interior (c : Classes.Primitive Δ)
    (hc : Classes.trace Δ c ⊆ closedPieceAmbientMap Δ F z '' intrinsicInterior B) :
    ∃ β : Classes.Primitive Γ, Φ β = c := by
  rw [ambient_image_interior] at hc
  let a := (Classes.representative Δ c).axis
  obtain ⟨x, hx, he⟩ := hc ⟨a 0, mem_range_self 0, rfl⟩
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ (a 0) x).mp he.symm
  have hsub : range (cutLiftAxis Δ c δ) ⊆ cutOpen Δ F := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, he'⟩ := hc ⟨a t, mem_range_self t, rfl⟩
    have hw' := cutComponent_subset Δ F z hw
    change OrbitSurface.projection Δ w ∉ cutTrace Δ F at hw'
    change OrbitSurface.projection Δ (δ • a t) ∉ cutTrace Δ F
    rw [OrbitSurface.projection_smul, ← he']
    exact hw'
  have hstart : cutLiftAxis Δ c δ 0 ∈ cutComponent Δ F z := by
    change δ • a 0 ∈ cutComponent Δ F z
    exact hδ.symm ▸ hx
  have hU : range (cutLiftAxis Δ c δ) ⊆ cutComponent Δ F z := by
    have hp := (isPreconnected_range (cutLiftAxis_isometry Δ c δ).continuous)
      |>.subset_connectedComponentIn (mem_range_self 0) hsub
    have he' := cutComponent_eq_of_mem Δ F z _ hstart
    exact he'.symm ▸ hp
  let u := liftInteriorAxis Δ F z c δ hU
  refine ⟨Classes.classOf Γ u, ?_⟩
  rw [ambientPrimitiveImage_class]
  conv_rhs => rw [← Classes.class_representative Δ c]
  apply (Classes.class_eq_iff Δ _ _).mpr
  apply Classes.relation_symm
  refine ⟨deckEquiv Δ δ, Or.inl ?_⟩
  simp only [u, promoteCutAxis, liftInteriorAxis, MulEquiv.symm_apply_apply]
  change deckEquiv Δ (cutLiftGenerator Δ c δ) = _
  simp only [cutLiftGenerator, map_mul, map_inv, MulEquiv.apply_symm_apply]

theorem boundary_projection_original (j : Fin (B).boundaries) :
    let i := boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)
    Φ ((R).curve j) = i.val.1.val :=
  ambientPrimitiveImage_boundary Δ F z hz hs hd _

/-- All fields of the original IntrinsicPiece are realized on the same actual finite-cut B/D. -/
def intrinsicPiece : IntrinsicPiece SΔ where
  model := B
  boundary := R
  double := doublingClassics Δ F z hz hf hs hd
  point := closedPieceAmbientMap Δ F z
  local_isometry := ambient_local_isometry Δ F z hz hf hs hd
  interior_injective := ambient_interior_injective Δ F z hz hf hs hd
  image_open := by rw [ambient_image_interior]; exact ambientComponentImage_open Δ F z
  image_connected := by
    rw [ambient_image_interior]
    exact isPreconnected_connectedComponentIn.image _
      (OrbitSurface.continuous_projection Δ).continuousOn
  primitiveProjection := Φ
  length_preserved := ambientPrimitiveImage_length Δ F z hz hs hd
  axis_map := ambientPrimitiveImage_axis_map Δ F z hz hs hd hf
  boundary_simple j := by
    rw [boundary_projection_original]
    exact hs _ (boundaryComponentLift Δ F hs hd z hz
      (physicalIndex Δ F z hz hf hs hd j)).val.1.property
  lift_interior := lift_interior Δ F z hz hf hs hd

/-- Whole data values identify the genuine original interface with the original source objects. -/
theorem intrinsicPiece_fields :
    (intrinsicPiece Δ F z hz hf hs hd).model = B ∧
      (intrinsicPiece Δ F z hz hf hs hd).boundary = R ∧
      (intrinsicPiece Δ F z hz hf hs hd).double = doublingClassics Δ F z hz hf hs hd ∧
      (intrinsicPiece Δ F z hz hf hs hd).point = closedPieceAmbientMap Δ F z ∧
      (intrinsicPiece Δ F z hz hf hs hd).primitiveProjection = Φ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem intrinsicPiece_project (x : ℍ) (hx : x ∈ C) :
    (intrinsicPiece Δ F z hz hf hs hd).point ((Q).project x) = OrbitSurface.projection Δ x :=
  finiteCutQuotientSurface_ambient_project Δ hf F hs hd z hz x hx

/-- Distinct ambient boundary classes are disjoint; duplicate physical sides remain allowed. -/
theorem intrinsicBoundaryData : IntrinsicBoundaryData SΔ (intrinsicPiece Δ F z hz hf hs hd) := by
  constructor
  intro i j hij
  change Disjoint (Classes.trace Δ (Φ ((R).curve i))) (Classes.trace Δ (Φ ((R).curve j)))
  rw [boundary_projection_original, boundary_projection_original]
  apply hd
  · exact (boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd i)).val.1.property
  · exact (boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)).val.1.property
  · change Φ ((R).curve i) ≠ Φ ((R).curve j) at hij
    simpa only [boundary_projection_original] using hij

/-- The actual chosen lift, original primitive length and pointwise period circle remain joint. -/
theorem physicalCurve_circle (j : Fin (B).boundaries) :
    let i := boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)
    ∃ e : AddCircle (Classes.length Δ i.val.1.val) ≃ₜ
        boundaryLineTrace Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
          (liftFrame Δ i.val.1.val i.val.2),
      (B).curves.length ((R).curve j) = Classes.length Δ i.val.1.val ∧
        ∀ t : ℝ, (e (t : AddCircle (Classes.length Δ i.val.1.val))).val.val.val =
          OrbitSurface.projection Γ (cutLiftAxis Δ i.val.1.val i.val.2 t) := by
  let i := boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)
  obtain ⟨e, he⟩ := cutLift_boundary_circle_homeomorph Δ F hs hd z hz
    i.val.1.val i.val.1.property i.val.2 i.property
  exact ⟨e, physicalCurve_period Δ F z hz hf hs hd j, he⟩

/-- Empty original cut has a genuinely empty intrinsic boundary catalog. -/
theorem physicalBoundary_zero_of_empty (hF : F = ∅) : (B).boundaries = 0 := by
  subst F
  have := finite_cut_empty_boundary Δ z
  have : IsEmpty (ConnectedComponents (boundary (pieceGroup Δ ∅ z) (pieceDomain Δ ∅ z))) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact Nat.card_of_isEmpty

end WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary
