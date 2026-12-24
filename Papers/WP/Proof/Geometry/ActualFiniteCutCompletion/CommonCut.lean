import Papers.WP.Proof.Geometry.ActualFiniteCutCompletion.SourceLift
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCompletion
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace

/-! Same actual finite cut, possibly different lift chambers, on the ORIGINAL
surface. Same image yields a deck transporter by the true existing factory
proof; the entire completion/slot correspondence is then constructed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.Stage1.ActualCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z₁ z₂ : ℍ) (hz₁ : z₁ ∈ FiniteCut.cutOpen l.group F) (hz₂ : z₂ ∈ FiniteCut.cutOpen l.group F)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "P₁" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z₁ hz₁ HF hs hd
local notation "P₂" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z₂ hz₂ HF hs hd
local notation "Q₁" => IntrinsicULift.sourcePiece B hc l P₁
local notation "Q₂" => IntrinsicULift.sourcePiece B hc l P₂

/-- Genuine source completion, with no desired isometry or slot bijection
premise: both pieces are the literal existing actual finite-cut creators. -/
def sourceSameCutCompletion
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model =
      (Q₂).point '' intrinsicInterior (Q₂).model) : SameImageCompletionData Q₁ Q₂ := by
  have hn : (P₁).point '' intrinsicInterior (P₁).model =
      (P₂).point '' intrinsicInterior (P₂).model := by
    rw [IntrinsicULift.sourcePiece_image,IntrinsicULift.sourcePiece_image] at hΩ
    exact (Set.image_injective.mpr (CoherentLift.sourceIsometry B.surface hc l).injective) hΩ
  exact sourcePieceCompletion B hc l P₁ P₂
    (FiniteCut.RegionCompletion.sameImageCompletion l.group F F z₁ z₂ HF hz₁ hz₂ hs hd hs hd hn)

/-- Every formal boundary still has a label in the SAME actual ambient cut.
The catalogue is full; projection need not be injective on formal indices. -/
lemma native_boundary_label_mem (j : Fin (P₁).model.boundaries) :
    (P₁).primitiveProjection ((P₁).boundary.curve j) ∈ F := by
  change Fin (FiniteCut.OriginalBD.borderedGeometry l.group F z₁ hz₁ HF hs hd).boundaries at j
  change FiniteCut.IntrinsicBoundary.ambientPrimitiveImage l.group F z₁ hz₁ hs hd
    ((FiniteCut.IntrinsicBoundary.boundaryRealization l.group F z₁ hz₁ HF hs hd).curve j) ∈ F
  rw [FiniteCut.IntrinsicBoundary.boundary_projection_original l.group F z₁ hz₁ HF hs hd j]
  exact (FiniteCut.boundaryComponentLift l.group F hs hd z₁ hz₁
    (FiniteCut.IntrinsicBoundary.physicalIndex l.group F z₁ hz₁ HF hs hd j)).val.1.property

/-- SAME ambient primitive labels are preserved, not merely boundary counts.
This follows from the actual common cut's disjointness, not a new global
trace-injectivity input, and allows two distinct slots with one ambient label. -/
theorem sourceSameCutCompletion_slot_label
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model =
      (Q₂).point '' intrinsicInterior (Q₂).model) (j : Fin (Q₁).model.boundaries) :
    (Q₁).primitiveProjection ((Q₁).boundary.curve j) =
      (Q₂).primitiveProjection ((Q₂).boundary.curve
        (IntrinsicCompletion.slotEquiv (sourceSameCutCompletion B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ) j)) := by
  let e := sourceSameCutCompletion B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ
  let a := (Q₁).primitiveProjection ((Q₁).boundary.curve j)
  let b := (Q₂).primitiveProjection ((Q₂).boundary.curve (IntrinsicCompletion.slotEquiv e j))
  let E := CoherentLift.primitiveEquiv B.surface hc B.curves l
  have ha : E a ∈ F := by
    change E (E.symm ((P₁).primitiveProjection ((P₁).boundary.curve j))) ∈ F
    rw [Equiv.apply_symm_apply]
    exact native_boundary_label_mem B hc l F hs hd z₁ hz₁ j
  have hb : E b ∈ F := by
    change E (E.symm ((P₂).primitiveProjection
      ((P₂).boundary.curve (IntrinsicCompletion.slotEquiv e j)))) ∈ F
    rw [Equiv.apply_symm_apply]
    exact native_boundary_label_mem B hc l F hs hd z₂ hz₂ _
  have htrace : B.curves.trace a = B.curves.trace b := IntrinsicCompletion.slotEquiv_ambient_trace e j
  by_contra hne
  have hne' : E a ≠ E b := fun h => hne (E.injective h)
  have hdis := (PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l a b).mp
    (hd _ ha _ hb hne')
  obtain ⟨x,hx⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty B a
  exact Set.disjoint_left.mp hdis hx (htrace ▸ hx)

/-- Each paired formal circle retains its exact original physical period. -/
theorem sourceSameCutCompletion_slot_length
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model =
      (Q₂).point '' intrinsicInterior (Q₂).model) (j : Fin (Q₁).model.boundaries) :
    (Q₁).model.curves.length ((Q₁).boundary.curve j) =
      (Q₂).model.curves.length ((Q₂).boundary.curve
        (IntrinsicCompletion.slotEquiv (sourceSameCutCompletion B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ) j)) := by
  rw [← (Q₁).length_preserved,← (Q₂).length_preserved,
    sourceSameCutCompletion_slot_label B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ j]

/-- Exact formal multiplicity over EVERY original ambient primitive label.
In particular both formal sides survive when their ambient images coincide. -/
theorem sourceSameCutCompletion_projection_fiber_card
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model =
      (Q₂).point '' intrinsicInterior (Q₂).model) (a : B.curves.Primitive) :
    (Finset.univ.filter (fun j : Fin (Q₁).model.boundaries =>
      (Q₁).primitiveProjection ((Q₁).boundary.curve j)=a)).card =
    (Finset.univ.filter (fun j : Fin (Q₂).model.boundaries =>
      (Q₂).primitiveProjection ((Q₂).boundary.curve j)=a)).card := by
  let e := sourceSameCutCompletion B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ
  let f := IntrinsicCompletion.slotEquiv e
  let E : {j : Fin (Q₁).model.boundaries // (Q₁).primitiveProjection ((Q₁).boundary.curve j)=a} ≃
      {j : Fin (Q₂).model.boundaries // (Q₂).primitiveProjection ((Q₂).boundary.curve j)=a} :=
    f.subtypeEquiv (fun j => by
      rw [sourceSameCutCompletion_slot_label B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ j])
  simpa only [Fintype.card_subtype] using Fintype.card_congr E

/-- Entire formal perimeter, with all repeated sides, is transported exactly. -/
theorem sourceSameCutCompletion_perimeter
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model =
      (Q₂).point '' intrinsicInterior (Q₂).model) :
    boundaryLength (Q₁).boundary = boundaryLength (Q₂).boundary := by
  let e := sourceSameCutCompletion B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ
  calc
    _ = ∑ j : Fin (Q₁).model.boundaries,
        (Q₂).model.curves.length ((Q₂).boundary.curve (IntrinsicCompletion.slotEquiv e j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact sourceSameCutCompletion_slot_length B hc l F hs hd z₁ z₂ hz₁ hz₂ hΩ j
    _ = _ := Equiv.sum_comp (IntrinsicCompletion.slotEquiv e)
      (fun j => (Q₂).model.curves.length ((Q₂).boundary.curve j))

end WP.V5.Stage1.ActualCompletion
