import Papers.WP.Proof.Geometry.ActualSelectedPieceContactDouble
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! A genuine simple primitive of the doubled chamber away from the whole
seam gives a genuinely new simple primitive of the original cut surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.External.HyperbolicPacking
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.PrimitiveTransport

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "hI" => pieceDomain_invariant Γ F z
local notation "hC" => pieceDomain_closed Γ F z
local notation "hK" => pieceDomain_geodesicallyConvex Γ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Γ F z (mem_cutComponent Γ F z hz)
local notation "hB" => selected_piece_boundary_isCompact Γ F hs hd z hz
local notation "E" => wallEvenSL Π C z hZ
local notation "T" => seamClasses Π C hI hC hK hG z hZ hB

section

include hs hd hz

private theorem original_chamber_axis_interior_of_nonseam (v : PrimitiveAxis (DeckGroup Π) C)
    (hNon : Classes.classOf E (promoteClosedCutAxis Π C hI hC hK hG z hZ
      (forgetAxis Π C v)) ∉ T) : range v.axis ⊆ interior C := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  have hRange : range v.axis ⊆ C := by rintro _ ⟨t,rfl⟩; exact v.in_domain t
  rcases isometric_axis_interior_or_frontier C hC hK v.axis v.isometry hRange with hIn | hFront
  · exact hIn
  · let c := Classes.classOf Π (forgetAxis Π C v)
    have hTrace : Classes.trace Π c ⊆ frontier (imageDomain Π C) := by
      change Classes.trace Π (Classes.classOf Π (forgetAxis Π C v)) ⊆ _
      rw [Classes.trace_classOf,← projected_frontier_eq Π C hI]
      exact image_mono hFront
    have hMem := (mem_boundaryClasses Π C hI hC hG hB c).mpr hTrace
    have hSeam := (mem_seamClasses Π C hI hC hK hG z hZ hB
      (promotePrimitiveClass Π C hI hC hK hG z hZ c)).mpr ⟨c,hMem,rfl⟩
    rw [show c = Classes.classOf Π (forgetAxis Π C v) from rfl,
      promotePrimitiveClass_classOf] at hSeam
    exact (hNon hSeam).elim

/-- A nonseam primitive in the actual double lies strictly within its
original cut component, with its entire literal lifted axis unchanged. -/
theorem actual_doubled_nonseam_chamber_axis_active (v : PrimitiveAxis (DeckGroup Π) C)
    (hNon : Classes.classOf E (promoteClosedCutAxis Π C hI hC hK hG z hZ
      (forgetAxis Π C v)) ∉ T) : range v.axis ⊆ cutComponent Γ F z := by
  rw [← pieceDomain_interior_eq_component Γ F z hz]
  exact original_chamber_axis_interior_of_nonseam Γ F hs hd z hz v hNon

/-- The same original axis promotes to a genuine new original primitive
geodesic with the exact length, simple trace and disjointness from the full old cut. -/
theorem original_new_simple_primitive_of_doubled_nonseam_axis
    (v : PrimitiveAxis (DeckGroup Π) C)
    (hNon : Classes.classOf E (promoteClosedCutAxis Π C hI hC hK hG z hZ
      (forgetAxis Π C v)) ∉ T)
    (hSimple : InjOn (OrbitSurface.projection E ∘ v.axis) (Ico 0 v.period)) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧ Classes.length Γ b = v.period ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  have hIn := original_chamber_axis_interior_of_nonseam Γ F hs hd z hz v hNon
  have hCut : range v.axis ⊆ cutComponent Γ F z :=
    (pieceDomain_interior_eq_component Γ F z hz) ▸ hIn
  let u := promoteInteriorCutAxis Γ F z (forgetAxis Π C v) hCut
  let b := Classes.classOf Γ u
  have hRaw : InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
    intro s hs' t ht' he
    apply hSimple hs' ht'
    have he' := (component_projection_eq_iff Γ F z (v.axis s) (v.axis t)
      (hCut (mem_range_self s)) (hCut (mem_range_self t))).mpr he
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Π _ _).mp he'
    exact (OrbitSurface.projection_eq_iff E _ _).mpr ⟨wallEvenSLInclusion Π C z hZ δ,hδ⟩
  have hTrace : Classes.trace Γ b = OrbitSurface.projection Γ '' range v.axis :=
    Classes.trace_classOf Γ u
  have hLength : Classes.length Γ b = v.period := Classes.length_classOf Γ u
  have hLink := (Classes.class_eq_iff Γ u (Classes.representative Γ b)).mp
    (Classes.class_representative Γ b).symm
  have hRep := (rawAxis_injOn_iff_of_relation Γ u (Classes.representative Γ b) hLink).mp hRaw
  have hAway (p : OrbitSurface Γ) (hp : p ∈ Classes.trace Γ b) : p ∉ cutTrace Γ F := by
    rw [hTrace] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    exact cutComponent_subset Γ F z (hCut hx)
  have hb0 : OrbitSurface.projection Γ (v.axis 0) ∈ Classes.trace Γ b := by
    rw [hTrace]
    exact mem_image_of_mem _ (mem_range_self 0)
  have hNew : b ∉ F := fun hb => hAway _ hb0 ⟨b,hb,hb0⟩
  refine ⟨b,hNew,hLength,hRep,?_,?_⟩
  · rw [hTrace]
    exact image_mono hCut
  · intro c hc
    exact disjoint_left.mpr (fun p hp hpc => hAway p hp ⟨c,hc,hpc⟩)

end

end WP.Geometry.HyperbolicModel.FiniteCut
