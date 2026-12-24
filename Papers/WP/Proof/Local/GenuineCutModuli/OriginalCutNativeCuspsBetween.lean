import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence

/-! An actual original marked parabolic determines the same incident
native cusp vertex after the equivariant cut comparison. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut (orderedCut original_cuspVertex_of_mem_pieceGroup factoryVertex)
open WP.Geometry.HyperbolicCusps

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))
  (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]
local notation "U" => orderedCut l.group (prescribedNativeTuple Γ l a)
local notation "V" => orderedCut k.group (prescribedNativeTuple Λ k b)

/-- Corresponding original positive peripheral words have exactly
corresponding native cusp incidence in the two genuine cut descriptors. -/
theorem originalTransportedNativeVertexEquiv_cuspVertex
    (p : primitiveParabolics l.group) (q : primitiveParabolics k.group)
    (hp : IsParabolicPSL (l.equivalence p.val : PSL2)) (d : Deck Λ)
    (hWord : f (l.equivalence p.val) = d*k.equivalence q.val*d⁻¹) :
    originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k
      (cuspVertex l.group U (Quotient.mk (parabolicCuspSetoid l.group) p)) =
    cuspVertex k.group V (Quotient.mk (parabolicCuspSetoid k.group) q) := by
  obtain ⟨c,hc,_⟩ := parabolic_fixes_unique_native_component Γ a ha (l.equivalence p.val) hp
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ a c
  obtain ⟨w,hw⟩ := componentRegion_nonempty Λ b (E c)
  let c' : Vertex Λ b := d⁻¹ • E c
  obtain ⟨w',hw'⟩ := componentRegion_nonempty Λ b c'
  have hq : componentAction Λ b (k.equivalence q.val) c' = c' := by
    change k.equivalence q.val • (d⁻¹ • E c) = d⁻¹ • E c
    have hFixed : f (l.equivalence p.val) • E c = E c :=
      (hE _ _).symm.trans (congrArg E hc)
    have he : k.equivalence q.val*d⁻¹ = d⁻¹*f (l.equivalence p.val) := by rw [hWord]; group
    rw [← mul_smul,he,mul_smul,hFixed]
  let gp : componentStabilizer Γ a c := ⟨l.equivalence p.val,hc⟩
  let gq : componentStabilizer Λ b c' := ⟨k.equivalence q.val,hq⟩
  let ap := (originalNativePieceStabilizerEquiv Γ l a c z hz).symm gp
  let aq := (originalNativePieceStabilizerEquiv Λ k b c' w' hw').symm gq
  have hp' : ap.val = (p.val : SL(2,ℝ)) := congrArg Subtype.val (l.equivalence.symm_apply_apply p.val)
  have hq' : aq.val = (q.val : SL(2,ℝ)) := congrArg Subtype.val (k.equivalence.symm_apply_apply q.val)
  rw [original_cuspVertex_of_mem_pieceGroup l.group U z
      ((prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1) p (hp' ▸ ap.property),
    original_cuspVertex_of_mem_pieceGroup k.group V w'
      ((prescribedNativeTuple_cutOpen Λ k b).symm ▸ hw'.1) q (hq' ▸ aq.property),
    originalTransportedNativeVertexEquiv_factoryVertex Γ Λ a b ha hb f E hE l k c z w hz hw]
  apply (originalNativeCutDownstairsVertexEquiv Λ k b).injective
  rw [originalNativeCutDownstairsVertexEquiv_factoryVertex Λ k b (E c) w hw,
    originalNativeCutDownstairsVertexEquiv_factoryVertex Λ k b c' w' hw']
  exact (Classical.downstairs_component_orbit Λ b hb (E c) c').mpr ⟨d⁻¹,rfl⟩

end WP.V5.Local.CutTree
