import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence

/-! The exact original equivariant chamber comparison fixes each native
cusp vertex whose original geometric peripheral word is fixed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup)
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut (original_cuspVertex_of_mem_pieceGroup factoryVertex)
open WP.Geometry.HyperbolicCusps

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
  (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
    E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))
local notation "U" => FiniteCut.MarkedCut.orderedCut l.group (prescribedNativeTuple Γ l cut)
local notation "B" => originalNativeCutDownstairsVertexEquiv Γ l cut
local notation "e" => original_marked_downstairs_chamber_equiv Γ cut f E hE hs

/-- The native cut descriptor's component permutation induced by the
original marking of the actual upstairs cut tree. -/
def originalNativeMarkedVertexEquiv : Components l.group U ≃ Components l.group U :=
  (B).trans ((e).trans (B).symm)

/-- The vertex correspondence on arbitrary actual open lifted points. -/
theorem originalNativeMarkedVertexEquiv_factoryVertex (c : Vertex Γ cut) (z w : ℍ)
    (hz : z ∈ componentRegion Γ cut c) (hw : w ∈ componentRegion Γ cut (E c)) :
    originalNativeMarkedVertexEquiv Γ l cut hs f E hE
      (factoryVertex l.group U z ((prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1)) =
      factoryVertex l.group U w ((prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hw.1) := by
  apply (B).injective
  change (B) ((B).symm ((e) ((B) _))) = _
  rw [(B).apply_symm_apply,originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut c z hz,
    originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut (E c) w hw,
    original_marked_downstairs_chamber_equiv_apply]

/-- A genuinely fixed original peripheral deck word fixes the actual
native cusp vertex, including its original cusp represented by that word. -/
theorem originalNativeMarkedVertexEquiv_cuspVertex (p : primitiveParabolics l.group)
    (hp : IsParabolicPSL (l.equivalence p.val : PSL2)) (d : Deck Γ)
    (hWord : f (l.equivalence p.val) = d*l.equivalence p.val*d⁻¹) :
    originalNativeMarkedVertexEquiv Γ l cut hs f E hE
      (cuspVertex l.group U (Quotient.mk (parabolicCuspSetoid l.group) p)) =
    cuspVertex l.group U (Quotient.mk (parabolicCuspSetoid l.group) p) := by
  obtain ⟨c,hc,_⟩ := parabolic_fixes_unique_native_component Γ cut hs (l.equivalence p.val) hp
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  let hz' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let g : componentStabilizer Γ cut c := ⟨l.equivalence p.val,hc⟩
  let a := (originalNativePieceStabilizerEquiv Γ l cut c z hz).symm g
  have ha : a.val = (p.val : SL(2,ℝ)) :=
    congrArg Subtype.val (l.equivalence.symm_apply_apply p.val)
  have hcp := original_cuspVertex_of_mem_pieceGroup l.group U z hz' p (ha ▸ a.property)
  apply (B).injective
  rw [hcp]
  change (B) ((B).symm ((e) ((B) _))) = _
  rw [(B).apply_symm_apply,originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut c z hz]
  exact original_marked_downstairs_cusp_fixed Γ cut f E hE hs (l.equivalence p.val) d hp hWord c hc

end WP.V5.Local.CutTree
