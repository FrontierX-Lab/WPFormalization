import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeAmbientCuspWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedPieces
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction

/-! The actual four-ended chamber uses the original stock marking with its
native ordered ambient cusp and signed physical half-wall words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier
open WP.V5.ReindexedCut WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {g n k : ℕ} (st : Stable g n)

local notation "AmbientRef" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "T" h:max => W.typeData 0 4 h

variable (l : SL2Lift (Deck (W.typeData g n st).reference.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

local notation "F" => orderedCut l.group κ
local notation "β" => peripheralCuspClassEquiv (AmbientRef).val l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "z" c:max => GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "Γ" c:max => cutSurface (AmbientRef).val l F (z c)
local notation "m" c:max => orderedNativeMixedLift AmbientRef l κ hi hs hd hf β c
local notation "hSub" c:max => original_finite_cut_deck_inclusion AmbientRef l F (z c) (Γ c) (m c) rfl

/-- The source stock (0,4) reference marks the original actual four-ended
chamber with its precise full ambient cusp and physical primitive words. -/
theorem original_stock_marking_of_ordered_native_four_ended_chamber
    (c : Fin (D).components) (hG : (D).genus c = 0) (hB : (D).boundaryCount c = 4)
    (h04 : Stable 0 4) :
    let a := Fintype.card {j : Fin n // (D).cuspVertex j = c}
    let b := Fintype.card {j : Fin k × Fin 2 // (D).edgeVertex j = c}
    let e := (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
    let f := (Fintype.equivFin {j : Fin k × Fin 2 // (D).edgeVertex j = c}).symm
    let E : Fin (a+b) ≃ Fin 4 := (originalPieceCuspWallOrder D c).trans (finCongr hB)
    let Q := orderedNativeMixedCusps AmbientRef l κ hi hs hd hf β c e
    let B := orderedNativeMixedBoundary AmbientRef l κ hi hs hd hf β c f
    let P' := reindexPeripheral (T h04).referencePeripheral E
    ∃ M : CoreMarking (T h04).reference (Γ c) P' Q B,
      (∀ j : Fin a, pslConjugateOrInverse ((P).generator (e j).val)
        (markedChamberDeckEmbedding (R := AmbientRef) M (hSub c) (P'.generator (Fin.castAdd b j)))) ∧
      ∀ j : Fin b, pslConjugateOrInverse (nativeReferencePSLAxis (AmbientRef).val l (κ (f j).val.1)).deck
        (Subgroup.inclusion (hSub c) (B.axis j).deck) := by
  intro a b e f E Q B P'
  obtain ⟨M,_,_,_⟩ := ordered_native_mixed_chamber_marked_point AmbientRef l κ hi hs hd hf β c e f
    (T h04).reference P' (reindexReferencePants (T h04).referencePeripheral E (T h04).pants) hG
  refine ⟨M,?_,fun j => original_reference_chamber_ordered_boundary_word AmbientRef l κ hi hs hd hf β c f j⟩
  intro j
  exact pslConjugate_trans (ordered_native_mixed_cusp_ambient_signed_word AmbientRef l P κ hi hs hd hf c e j)
    (pslConjugate_symm (pslConjugate_inclusion (hSub c) (M.cusp_labels j)))

#print axioms original_stock_marking_of_ordered_native_four_ended_chamber

end WP.V5.BoundaryRelabelProposal
