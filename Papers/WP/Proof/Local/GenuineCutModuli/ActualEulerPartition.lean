import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedEulerIncidence

/-! The pieces indexed by the labelled descriptor form an open connected partition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
universe u v w u' v'
variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u, v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n r : ℕ} {hg : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b c : Fin r → PSLAxis S.reference.val) (hb : IsSimpleCut S.reference.val b)
  (hc' : IsSimpleCut S.reference.val c)
local notation "Γ" => S.reference.val
local notation "Δ" => l.group
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "κ" => prescribedNativeTuple Γ l b

open WP.V5.Local.BorderedSource WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

variable {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    {Y : BorderedGeometry.{u', v'}} (Q : IntrinsicPiece Y)
    (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ))
    (β : Fin r → Q.model.curves.Primitive)
    (hi : ∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model)
    (hs : ∀ i, SimpleTrace Q.model (β i))
    (hd : Pairwise (fun i j => Disjoint (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))))
local notation "Λ" => BorderedWP.markedImage ρ
local notation "Wb" => fun i => C.markedAxisEquiv.symm (Q.model.curves.representative (β i))
local notation "f" => markedReferenceDeckEquiv ρ

include hi hs hd

set_option maxHeartbeats 1300000 in
-- The lifted representative may vary but its image must be fixed, including for loops.
theorem actual_euler_piece_partition
    (hY : Y.surface.domain = univ)
    (q : PSL2)
    (hp : ∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (Λ).val.group),
      Q.point (C.point ⟨projection Λ x, ⟨x, hx, rfl⟩⟩) = Y.surface.project (q • x))
    (D : MulticurveCutData n r)
    (hm : markedOrderedDescriptor S l D
      (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i)))) :
    ∃ U : Fin D.components → Set Y.surface.Point,
      (∀ i, realizedEuler Y.surface (U i) (orderedVertexEuler D i)) ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsConnected (U i)) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → i = j) ∧
      (∀ x, x ∈ cutPieceImage Q β ↔ ∃ i, x ∈ U i) ∧
      (∀ j, ∃ v : Vertex Λ (Wb), componentAction Λ (Wb) (f ((P).generator j)) v = v ∧
        U (D.cuspVertex j) = gluedChamberImage ρ Q C β q v) ∧
      ∀ i, ∃ v : Fin 2 → Vertex Λ (Wb), v 0 ≠ v 1 ∧ ∀ j,
        (orderedLiftedWall Λ (Wb) i 1).val ⊆ frontier (componentRegion Λ (Wb) (v j)) ∧
        U (D.edgeVertex (i,j)) = gluedChamberImage ρ Q C β q (v j) := by
  obtain ⟨V,hχ,hc,hw⟩ := marked_euler_incidence S l ρ Q C β hi hs hd hY q hp D hm
  choose a ha using fun i => downstairsComponent_surjective Λ (Wb) (V i)
  let U i := gluedChamberImage ρ Q C β q (a i)
  have hU (i) := glued_chamber_open_connected ρ Q C β hi hs hd q hY (a i)
  have hread (i) (v) (h : V i = downstairsComponent Λ (Wb) v) :
      U i = gluedChamberImage ρ Q C β q v :=
    glued_chamber_same_image ρ Q C β hs hd q hp _ _ ((ha i).trans h)
  refine ⟨U,?_,fun i => (hU i).1,fun i => (hU i).2,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨v,hv,he⟩ := hχ i
    rw [hread i v hv]
    exact he
  · intro i j x hx hy
    apply V.injective
    rw [← ha,← ha]
    exact glued_chamber_overlap_readout ρ Q C β hs hd q hp _ _ ⟨x,hx,hy⟩
  · intro x
    rw [glued_chamber_cover ρ Q C β hi q hp]
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      exact ⟨_,(hread _ v (V.apply_symm_apply _)).symm ▸ hv⟩
    · rintro ⟨i,hx⟩
      exact mem_iUnion.mpr ⟨a i,hx⟩
  · intro j
    obtain ⟨v,hv,hfix⟩ := hc j
    exact ⟨v,hfix,hread _ _ hv⟩
  · intro i
    obtain ⟨v,hne,hv⟩ := hw i
    exact ⟨v,hne,fun j => ⟨(hv j).2,hread _ _ (hv j).1⟩⟩

end WP.V5.GenuineChildCut
