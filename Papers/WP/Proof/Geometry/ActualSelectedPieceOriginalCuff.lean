import Papers.WP.Proof.Geometry.ActualSelectedPieceNewEssential
import Papers.WP.Proof.Geometry.ActualSelectedPieceNoncyclic
import Papers.WP.Proof.Geometry.ActualDoubleCarriedEssentialAxis
import Papers.WP.Proof.Geometry.ActualOriginalClassFromDouble
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple

/-! The original selected cut contains a new simple cuff when its finite
area exceeds the area of a pair of pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain CompleteFiniteType
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport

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
local notation "E" => wallEvenSL Π C z hZ

section

include hs hd hz

/-- The selected essential doubled frontier has an original primitive cuff
with the exact length of the same tightened doubled geodesic. -/
theorem original_simple_cuff_length_of_doubled_essential_frontier
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
      (pieceDomain_finite_area Γ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let l := completeBorderedGeometry_originalMatrixLift E hED
    ∀ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (x : ℍ) (hx : B.surface.project x ∈ D.region) (b : B.curves.Primitive),
      PathConnectedSpace D.region → LocallyPathConnectedSpace D.region →
      carrierSubgroup B.surface rfl l D.region x hx ≤ Π →
      b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
        (sourceLoopStraightening B rfl l) →
      primitiveEquiv B.surface rfl B.curves l b ∉
        seamClasses Π C hI hC hK hG z hZ (selected_piece_boundary_isCompact Γ F hs hd z hz) →
      SimpleTrace B b → ∃ b' : Classes.Primitive Γ, b' ∉ F ∧
        Classes.length Γ b' = B.curves.length b ∧
        InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b').axis)
          (Ico 0 (Classes.length Γ b')) ∧
        Classes.trace Γ b' ⊆ ambientComponentImage Γ F z ∧
        ∀ c ∈ F, Disjoint (Classes.trace Γ b') (Classes.trace Γ c) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro hED B l N D x hx b hPath hLocal hSub hb hNon hSimple
  let : PathConnectedSpace D.region := hPath
  let : LocallyPathConnectedSpace D.region := hLocal
  obtain ⟨v,hv⟩ := actual_double_carried_essential_axis Π C hI hC hK hG z hZ
    hED N D x hx hSub b hb
  let u := promoteClosedCutAxis Π C hI hC hK hG z hZ (forgetAxis Π C v)
  let j := Classes.representative E (Classes.classOf E u)
  let c := primitiveEquiv B.surface rfl B.curves l b
  have hRaw : InjOn (OrbitSurface.projection E ∘ (Classes.representative E c).axis)
      (Ico 0 (Classes.length E c)) := (primitiveEquiv_simpleTrace_iff B rfl l b).mp hSimple
  have hRep : InjOn (OrbitSurface.projection E ∘ j.axis) (Ico 0 j.period) := by
    have hlen : Classes.length E (Classes.classOf E u) = j.period :=
      (congrArg (Classes.length E) (Classes.class_representative E _)).symm.trans
        (Classes.length_classOf E j)
    rw [show c = Classes.classOf E u from hv.symm,hlen] at hRaw
    exact hRaw
  have hRelation := (Classes.class_eq_iff E u j).mp (Classes.class_representative E _).symm
  have hRaw' := (rawAxis_injOn_iff_of_relation E u j hRelation).mpr hRep
  have hNon' : Classes.classOf E u ∉
      seamClasses Π C hI hC hK hG z hZ (selected_piece_boundary_isCompact Γ F hs hd z hz) :=
    hv.symm ▸ hNon
  obtain ⟨b',hb',hlen',hSimple',hTrace',hDis'⟩ :=
    original_new_simple_primitive_of_doubled_nonseam_axis Γ F hs hd z hz v hNon' hRaw'
  have hRead := primitiveEquiv_length B.surface rfl B.curves l b
  change Classes.length E c = B.curves.length b at hRead
  have hLen : v.period = Classes.length E c :=
    (Classes.length_classOf E u).symm.trans (congrArg (Classes.length E) hv)
  exact ⟨b',hb',hlen'.trans (hLen.trans hRead),hSimple',hTrace',hDis'⟩

/-- Every selected original cut component of finite area greater than
one pair of pants has a new simple primitive disjoint from the entire cut. -/
theorem exists_actual_selected_piece_new_simple_cuff
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hF : F.Nonempty)
    (hArea : 2 * Real.pi < (OrbitSurface.area Π (imageDomain Π C)).toReal) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
    (pieceDomain_finite_area Γ hFinite F z hz)
  let B := completeBorderedGeometry E hED
  let l := completeBorderedGeometry_originalMatrixLift E hED
  have hFront := selected_piece_frontier_nonempty Γ F z hz hF
  have hNC := selected_piece_not_isCyclic_of_finite_area_boundary Γ F hs hd z hz hFinite hFront
  obtain ⟨N,D,x,hx,b,hPath,hLocal,hSub,hb,hNon,hSimple⟩ :=
    exists_actual_selected_piece_new_essential_contact_frontier_with_carrier
      Γ F hs hd z hz hFinite hNC hFront hArea
  obtain ⟨b',hb',_,hSimple',hTrace',hDis'⟩ :=
    original_simple_cuff_length_of_doubled_essential_frontier Γ F hs hd z hz hFinite
      N D x hx b hPath hLocal hSub hb hNon hSimple
  exact ⟨b',hb',hSimple',hTrace',hDis'⟩

end

end WP.Geometry.HyperbolicModel.FiniteCut
