import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledOrbitMembership
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedCutChamberLabels

/-! A fixed reference lift decides membership without choosing a second axis system. -/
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
universe u v w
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

theorem marked_descriptor_at_given_axes (A : MulticurveCutData n r)
    (x : Fin r → ReferenceWordClass Γ) (hx : ∀ i, referenceWordClass (b i).deck = x i) :
    markedOrderedDescriptor S l A x ↔
      Nonempty ((orderedReferenceDescriptor S l b hb).Isomorphism A) := by
  constructor
  · rintro ⟨d,hd,he,⟨I⟩⟩
    have h : (fun i => referenceWordClass (d i).deck) ∈
        MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (b i).deck) := by
      rw [funext he,funext hx]
      exact MulAction.mem_orbit_self _
    obtain ⟨J⟩ := original_native_cut_isomorphism_of_reference_orbit S l b d hb hd h
    exact ⟨J.trans I⟩
  · exact fun h => ⟨b,hb,hx,h⟩

universe z

theorem marked_ordered_orbit_unique
    (T : MulticurveTopology.{u, v, w, z} G₀ H₀)
    (x : Fin r → ReferenceWordClass Γ) (o p : T.Orbit g n r)
    (ho : markedOrderedDescriptor S l (T.cut o) x)
    (hp : markedOrderedDescriptor S l (T.cut p) x) : o = p := by
  obtain ⟨d,hd,he,⟨I⟩⟩ := ho
  obtain ⟨J⟩ := (marked_descriptor_at_given_axes S l d hd _ x he).mp hp
  exact T.cut_classifies o p ⟨I.symm.trans J⟩

end WP.V5.GenuineChildCut
