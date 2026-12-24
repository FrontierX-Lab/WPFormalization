import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedDownstairsChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! Translate the exact marked cut-tree action into the original native
SL component and effective piece-stabilizer coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers
open WP.V5.Task2.CriticalMoving.Joint (lift_action liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup pieceGroup_le pieceStabilizer cutComponent)
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut (factoryVertex)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ)
local notation "U" => FiniteCut.MarkedCut.orderedCut l.group (prescribedNativeTuple Γ l cut)

/-- The coherent original quotient map identifies the exact complements
of the actual PSL and native SL cuts. -/
def originalNativeCutDownstairsHomeomorph : complement l.group U ≃ₜ DownstairsPoint Γ cut := by
  let Q := liftHomeomorph Γ l
  refine Q.subtype (fun p => ?_)
  induction p using Quotient.inductionOn with
  | _ z =>
    change z ∈ FiniteCut.cutOpen l.group U ↔ z ∈ CutTree.cutOpen Γ cut
    rw [prescribedNativeTuple_cutOpen]

/-- Exactly the same actual connected components in the native quotient
coordinates and in the original geometric PSL quotient. -/
def originalNativeCutDownstairsVertexEquiv : Components l.group U ≃ DownstairsVertex Γ cut := by
  let E := originalNativeCutDownstairsHomeomorph Γ l cut
  refine ⟨E.continuous.connectedComponentsMap,E.symm.continuous.connectedComponentsMap,?_,?_⟩
  · intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,E.symm_apply_apply]
  · intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,E.apply_symm_apply]

/-- The chosen exact chamber correspondence is determined by any actual
point in that open lifted chamber. -/
theorem originalNativeCutDownstairsVertexEquiv_factoryVertex
    (c : Vertex Γ cut) (z : ℍ) (hz : z ∈ componentRegion Γ cut c) :
    originalNativeCutDownstairsVertexEquiv Γ l cut (factoryVertex l.group U z
      ((prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1)) = downstairsComponent Γ cut c := by
  rw [← hz.2]
  rfl

private theorem originalNativePiece_mem_iff (c : Vertex Γ cut) (z : ℍ)
    (hz : z ∈ componentRegion Γ cut c) (a : l.group) :
    (a : SL(2,ℝ)) ∈ pieceGroup l.group U z ↔ l.equivalence a ∈ componentStabilizer Γ cut c := by
  have hP : (a : SL(2,ℝ)) ∈ pieceGroup l.group U z ↔ a ∈ pieceStabilizer l.group U z := by
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp h
      have hba : b = a := Subtype.ext he
      exact hba ▸ hb
    · exact fun h => Subgroup.mem_map.mpr ⟨a,h,rfl⟩
  rw [hP,mem_componentStabilizer_iff_region]
  have hC := prescribedNativeTuple_chamber_eq Γ l cut c hz
  change ((fun w : ℍ => (a : SL(2,ℝ)) • w) '' cutComponent l.group U z = cutComponent l.group U z) ↔ _
  have hAct : (fun w : ℍ => (a : SL(2,ℝ)) • w) = fun w : ℍ => (l.equivalence a : PSL2) • w :=
    funext fun w => (lift_action Γ l a w).symm
  rw [hAct,hC]

/-- The original native matrix stabilizer is the same actual chamber
stabilizer in the coherent coordinates. -/
def originalNativePieceStabilizerEquiv (c : Vertex Γ cut) (z : ℍ)
    (hz : z ∈ componentRegion Γ cut c) : pieceGroup l.group U z ≃* componentStabilizer Γ cut c := by
  let a (g : pieceGroup l.group U z) : l.group := ⟨g.val,pieceGroup_le l.group U z g.property⟩
  refine {
    toFun := fun g => ⟨l.equivalence (a g),(originalNativePiece_mem_iff Γ l cut c z hz (a g)).mp g.property⟩
    invFun := fun g => ⟨(l.equivalence.symm g.val : SL(2,ℝ)),
      (originalNativePiece_mem_iff Γ l cut c z hz (l.equivalence.symm g.val)).mpr (by
        rw [l.equivalence.apply_symm_apply]; exact g.property)⟩
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro g
    apply Subtype.ext
    exact congrArg (fun x : l.group => (x : SL(2,ℝ))) (l.equivalence.symm_apply_apply (a g))
  · intro g
    apply Subtype.ext
    exact l.equivalence.apply_symm_apply g.val
  · intro g d
    apply Subtype.ext
    exact map_mul l.equivalence (a g) (a d)

/-- In the original full geometric marking, the two exact native closed
piece groups are the same corresponding subgroup of the ambient action. -/
def originalMarkedNativePieceEquiv (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
    (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
      E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))
    (c : Vertex Γ cut) (z w : ℍ) (hz : z ∈ componentRegion Γ cut c)
    (hw : w ∈ componentRegion Γ cut (E c)) :
    pieceGroup l.group U z ≃* pieceGroup l.group U w :=
  (originalNativePieceStabilizerEquiv Γ l cut c z hz).trans
    ((original_marked_componentStabilizerEquiv Γ cut f E hE c).trans
      (originalNativePieceStabilizerEquiv Γ l cut (E c) w hw).symm)

/-- The original ambient plane homeomorphism is equivariant for those
precise native piece group equivalences on the complete lift. -/
theorem originalMarkedNativePieceEquiv_action (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
    (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
      E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))
    (c : Vertex Γ cut) (z w : ℍ) (hz : z ∈ componentRegion Γ cut c)
    (hw : w ∈ componentRegion Γ cut (E c)) (G : ℍ ≃ₜ ℍ)
    (hG : ∀ (g : Deck Γ) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (a : pieceGroup l.group U z) (p : ℍ) :
    G ((a : SL(2,ℝ)) • p) = (originalMarkedNativePieceEquiv Γ l cut f E hE c z w hz hw a : SL(2,ℝ)) • G p := by
  let b : l.group := ⟨a.val,pieceGroup_le l.group U z a.property⟩
  let d := l.equivalence.symm (f (l.equivalence b))
  change G ((b : SL(2,ℝ)) • p) = (d : SL(2,ℝ)) • G p
  rw [← lift_action Γ l b, hG,← lift_action Γ l d]
  rw [show l.equivalence d = f (l.equivalence b) from l.equivalence.apply_symm_apply _]

end WP.V5.Local.CutTree
