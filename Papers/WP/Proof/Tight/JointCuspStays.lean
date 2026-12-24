import Papers.WP.Proof.Tight.JointCuspTie
import Papers.WP.Proof.Local.CutPairInterior.Membership
import Papers.WP.Proof.Local.CutPairInterior.Interior
import Papers.WP.Proof.Local.PositiveGenusScreen.LiftedMembership
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalSide
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricMarkingPantsImage
import Papers.WP.Proof.Local.SupportConjugation.Axes

/-! A geodesic that can be moved into a cuff stabilizer chamber is
either that cuff or disjoint from it on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspStays

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
open WP WP.External WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CutPairInterior WP.V5.Local.PositiveGenusScreen WP.V5.Local.CoreSL
open WP.V5.Local.SupportConjugation WP.V5.Local.BasedCarrier
open WP.V5.Local.MarkedReference
open WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (E : ReferencePants R P g) (i : Fin (pantsDimension g n))

local notation "a₀" => E.axis i
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
include l

set_option maxHeartbeats 1200000 in
-- Identify the native piece group using the actual chamber stabilizer.
lemma inside (v : CutComponent (a₀)) (b : PSLAxis R.val)
    (hb : b.deck ∈ componentStabilizer (a₀) v) :
    Disjoint (curveTrace (a₀)) (curveTrace b) ∨ pslConjugateOrInverse (a₀).deck b.deck := by
  classical
  let c := Classes.classOf l.group (axisToNative R.val l (a₀))
  let F : Finset (Classes.Primitive l.group) := {c}
  let u := axisToNative R.val l b
  have hc : Classes.trace l.group c = π '' range (a₀).axis := Classes.trace_classOf _ _
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe v
  have hz' : z.val ∈ componentRegion (a₀) v := ⟨z, hz, rfl⟩
  have hK : cutComponent l.group F z.val = componentRegion (a₀) v :=
    singleton_native_chamber_eq_physical_side R.val l (a₀) c hc v z.val hz'
  have hOpen : z.val ∈ cutOpen l.group F := by
    rw [singleton_native_cut_open_eq_physical R.val l (a₀) c hc]
    exact z.property
  have hmem : (((deckEquiv l.group).symm u.deck : l.group) : SL(2,ℝ)) ∈
      pieceGroup l.group F z.val := by
    apply actual_psl_component_stabilizer_mem_pieceGroup R.val l F (cutOpen l.group F)
      z.val hOpen subset_rfl
    change ((axisDeckEquiv R.val l) ((axisDeckEquiv R.val l).symm b.deck) : PSL2) ∈
      (MulAction.stabilizer (Deck R.val) (cutComponent l.group F z.val)).map
        R.val.val.group.subtype
    rw [MulEquiv.apply_symm_apply, hK]
    exact Subgroup.mem_map.mpr ⟨b.deck, hb, rfl⟩
  have hInside := original_axis_in_pieceDomain_of_deck_mem l.group F z.val hOpen u hmem
  have hs : ∀ d ∈ F, InjOn (π ∘ (Classes.representative l.group d).axis)
      (Ico 0 (Classes.length l.group d)) := by
    intro d hd
    have he : d = c := Finset.mem_singleton.mp hd
    subst d
    let T := actualReferencePantsCut R l P E
    have he' : c = T.classes i := (T.class_eq i).symm
    rw [he']
    exact T.simple i
  have hd : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → Disjoint (Classes.trace l.group d)
      (Classes.trace l.group e) := by
    intro d hd e he h
    exact (h ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  rcases axis_in_component_or_class_mem_cut l.group F hs hd z.val hOpen u hInside with h | h
  · left
    have hj := trace_disjoint_cut_of_axis_in_component l.group F z.val u h
    have hj' : Disjoint (Classes.trace l.group c) (Classes.trace l.group (Classes.classOf
        l.group u)) := by
      apply hj.symm.mono_left
      intro x hx
      exact ⟨c, Finset.mem_singleton_self _, hx⟩
    rw [hc, Classes.trace_classOf] at hj'
    let H := quotientHomeomorph R.val l
    have hI := Set.disjoint_image_of_injective H.injective hj'
    rw [image_image, image_image] at hI
    exact hI
  right
  exact CuspMinimum.native_eq R.val l (a₀) b (Finset.mem_singleton.mp h).symm

lemma dichotomy (b : PSLAxis R.val)
    (hb : ¬ CuspCrossing.Crosses (a₀) (E.sides i) b.deck) :
    Disjoint (curveTrace (a₀)) (curveTrace b) ∨ pslConjugateOrInverse (a₀).deck b.deck := by
  obtain ⟨_, ⟨d, rfl⟩, h⟩ := not_not.mp hb
  let b' := conjugateAxis R.val d b
  have h' : Disjoint (curveTrace (a₀)) (curveTrace b') ∨
      pslConjugateOrInverse (a₀).deck b'.deck :=
    h.elim (fun h => inside l E i (E.sides i).left b' h)
      (fun h => inside l E i (E.sides i).right b' h)
  rcases h' with h' | ⟨e, he⟩
  · left
    have he : curveTrace b' = curveTrace b :=
      pslAxisTrace_eq_of_conjugateOrInverse b b' ⟨d, Or.inl rfl⟩
    rwa [he] at h'
  right
  refine ⟨d⁻¹ * e, ?_⟩
  have h₀ : b.deck = d⁻¹ * b'.deck * d := by
    change b.deck = d⁻¹ * (d * b.deck * d⁻¹) * d
    group
  rcases he with he | he
  · left
    rw [h₀, he]
    group
  right
  rw [h₀, he]
  group

end WP.V5.GenuineChildCut.CuspStays
end
