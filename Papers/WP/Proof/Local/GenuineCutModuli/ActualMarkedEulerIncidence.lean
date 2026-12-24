import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceEulerIncidence

/-! Transport each actual reference vertex Euler number by the original plane marking. -/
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

set_option maxHeartbeats 1800000 in
-- Use the lifted incidence pair for a loop as well as for an edge joining distinct components.
theorem marked_euler_incidence
    (hY : Y.surface.domain = univ)
    (q : PSL2)
    (hp : ∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (Λ).val.group),
      Q.point (C.point ⟨projection Λ x, ⟨x, hx, rfl⟩⟩) = Y.surface.project (q • x))
    (D : MulticurveCutData n r)
    (hm : markedOrderedDescriptor S l D
      (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i)))) :
    ∃ V : Fin D.components ≃ DownstairsVertex Λ (Wb),
      (∀ i, ∃ v : Vertex Λ (Wb), V i = downstairsComponent Λ (Wb) v ∧
        realizedEuler Y.surface (gluedChamberImage ρ Q C β q v) (orderedVertexEuler D i)) ∧
      (∀ j, ∃ v : Vertex Λ (Wb), V (D.cuspVertex j) = downstairsComponent Λ (Wb) v ∧
        componentAction Λ (Wb) (f ((P).generator j)) v = v) ∧
      ∀ i, ∃ v : Fin 2 → Vertex Λ (Wb), v 0 ≠ v 1 ∧ ∀ j,
        V (D.edgeVertex (i,j)) = downstairsComponent Λ (Wb) (v j) ∧
        (orderedLiftedWall Λ (Wb) i 1).val ⊆ frontier (componentRegion Λ (Wb) (v j)) := by
  obtain ⟨a,ha,hword,E,A,hE,hA,_,hwall⟩ := interior_cut_labelled_chambers ρ C β hi hs hd
  obtain ⟨I⟩ := (marked_descriptor_at_given_axes S l a ha D _
    (fun i => congrArg referenceWordClass (hword i))).mp hm
  obtain ⟨V,hEuler,hc,he⟩ := reference_euler_incidence.{u,v,w,u'} S l a ha
  let J := I.symm
  refine ⟨J.vertexEquiv.trans (V.trans A),?_,?_,?_⟩
  · intro i
    obtain ⟨x,z,hz,hx,hmodel⟩ := hEuler (J.vertexEquiv i)
    refine ⟨E x,?_,?_⟩
    · simp only [Equiv.trans_apply,hx,hA]
    have hj : orderedVertexEuler D i =
        orderedVertexEuler (orderedReferenceDescriptor S l a ha) (J.vertexEquiv i) := by
      unfold orderedVertexEuler
      rw [J.boundaryCount_eq,J.genus_eq]
    rw [hj]
    apply hmodel
    let L₀ := originalNativePieceStabilizerEquiv Γ l a x z hz
    let L₁ := originalTransportedComponentStabilizerEquiv Γ Λ a (Wb) (f) E hE x
    obtain ⟨G,_,hG⟩ := ρ.property.marking
    refine marked_chamber_realization ρ Q C β hi hs hd q hp hY (E x)
      (L₀.trans L₁) G ?_
    intro g₀ t
    let g₁ : l.group := ⟨g₀.val,FiniteCut.pieceGroup_le _ _ _ g₀.property⟩
    change G ((g₁ : SL(2, ℝ)) • t) = ((f) (l.equivalence g₁) : PSL2) • G t
    rw [← lift_action Γ l g₁]
    exact hG _ _
  · intro j
    obtain ⟨v,hv,hp⟩ := hc j
    refine ⟨E v,?_,?_⟩
    · simp only [Equiv.trans_apply,J.cusp_eq,hv,hA]
    · rw [← hE,hp]
  · intro i
    obtain ⟨v,hne,hv⟩ := he i
    let t (j : Fin 2) := if J.flip i then j.rev else j
    refine ⟨fun j => E (v (t j)),?_,?_⟩
    · intro h
      have ht : v (t 0) = v (t 1) := E.injective h
      unfold t at ht
      cases h : J.flip i
      · rw [h] at ht
        exact hne ht
      · rw [h] at ht
        exact hne ht.symm
    · intro j
      obtain ⟨hh,hk⟩ := hv (t j)
      constructor
      · simp only [Equiv.trans_apply,J.edge_eq]
        exact (congrArg A hh).trans (hA _)
      · have h := (hwall i 1 (v (t j))).mp hk
        rwa [map_one] at h

end WP.V5.GenuineChildCut
