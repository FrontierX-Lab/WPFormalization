import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedIncidenceInComplement

/-! Every ordered marked cut has actual labelled components in the glued open subsurface. -/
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
-- Read the marked orbit on connected components of the parent after the entire ordered deletion.
theorem glued_labelled_vertex_fibre
    (hY : Y.surface.domain = univ)
    (q : PSL2)
    (hp : ∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (Λ).val.group),
      Q.point (C.point ⟨projection Λ x, ⟨x, hx, rfl⟩⟩) = Y.surface.project (q • x))
    (D : MulticurveCutData n r)
    (hm : markedOrderedDescriptor S l D
      (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i)))) :
    ∃ V : Fin D.components ≃ ConnectedComponents (cutPieceImage Q β),
      (∀ j, ∃ v : Vertex Λ (Wb), componentAction Λ (Wb) (f ((P).generator j)) v = v ∧
        ∀ x : cutPieceImage Q β, x.val ∈ gluedChamberImage ρ Q C β q v ↔
          ConnectedComponents.mk x = V (D.cuspVertex j)) ∧
      ∀ i, ∃ v : Fin 2 → Vertex Λ (Wb), v 0 ≠ v 1 ∧ ∀ j,
        (orderedLiftedWall Λ (Wb) i 1).val ⊆ frontier (componentRegion Λ (Wb) (v j)) ∧
        ∀ x : cutPieceImage Q β, x.val ∈ gluedChamberImage ρ Q C β q (v j) ↔
          ConnectedComponents.mk x = V (D.edgeVertex (i,j)) := by
  obtain ⟨e,he⟩ := glued_chamber_component_equiv ρ Q C β hi hs hd q hp hY
  obtain ⟨V,hc,hw⟩ := marked_incidence_in_complement S l ρ Q C β hi hs hd D hm
  refine ⟨V.trans e,?_,?_⟩
  · intro j
    obtain ⟨v,hv,hfix⟩ := hc j
    refine ⟨v,hfix,fun x => ?_⟩
    rw [Equiv.trans_apply,hv]
    exact he v x
  · intro i
    obtain ⟨v,hne,hv⟩ := hw i
    refine ⟨v,hne,fun j => ⟨(hv j).2,fun x => ?_⟩⟩
    rw [Equiv.trans_apply,(hv j).1]
    exact he (v j) x

end WP.V5.GenuineChildCut
