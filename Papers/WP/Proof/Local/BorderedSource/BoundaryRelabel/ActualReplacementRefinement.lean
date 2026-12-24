import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementNonloop
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementRefinedCut

/-! The exact replacement multicurve keeps the original coarse chamber
and has two genuinely different fine vertices at its new cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "K" => orderedCut Δ (κ ∘ ι)

include hi hs hd in
theorem actual_ordered_replacement_refinement_has_nonloop_cuff
    (e : Fin r) (hOmit : ∀ i : Fin r, i ∉ range ι ↔ i = e)
    (a : PrimitiveAxis (DeckGroup Δ) univ) (ha : (primitiveLoop Δ a).Simple)
    (z : ℍ) (hz : z ∈ cutOpen Δ K)
    (hInside : (primitiveLoop Δ a).trace ⊆ ambientComponentImage Δ K z)
    (hSeparate : ¬ IsPreconnected (ambientComponentImage Δ K z \ (primitiveLoop Δ a).trace)) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' e = Classes.classOf Δ a ∧ κ' ∘ ι = κ ∘ ι ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) := by
  obtain ⟨κ',he,hKeep,hI,hS,hD⟩ := actual_ordered_primitive_replacement_refined_cut Δ κ hi hs hd
    ι e hOmit a ha (hInside.trans (ambient_image_subset Δ K z))
  have hK : orderedCut Δ (κ' ∘ ι) = K := congrArg (orderedCut Δ) hKeep
  have hz' : z ∈ cutOpen Δ (orderedCut Δ (κ' ∘ ι)) := hK.symm ▸ hz
  have hTrace : Classes.trace Δ (κ' e) = (primitiveLoop Δ a).trace := by
    rw [he,Classes.trace_classOf]
    ext p
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact primitive_axis_mem_trace Δ a t
    · rintro ⟨t,rfl⟩
      exact ⟨a.axis ((t : ℝ)*a.period),mem_range_self _,rfl⟩
  refine ⟨κ',hI,hS,hD,he,hKeep,
    ordered_cuff_is_nonloop_of_disconnected_chamber Δ κ' hI hS hD hf β ι e hOmit z hz' ?_ ?_⟩
  · simpa only [hTrace,hK] using hInside
  · simpa only [hTrace,hK] using hSeparate

#print axioms actual_ordered_replacement_refinement_has_nonloop_cuff

end WP.V5.BoundaryRelabelProposal
