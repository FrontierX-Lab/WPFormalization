import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedGraphRecognition
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles

/-! Each actual simple interior tuple identifies a unique prescribed orbit on the WP slice. -/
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

universe z

variable (T : MulticurveTopology.{u, v, w, z} G₀ H₀)

theorem ordered_reference_orbit_realized :
    ∃ o : T.Orbit g n r,
      Nonempty ((orderedReferenceDescriptor S l b hb).Isomorphism (T.cut o)) := by
  let h := prescribedNativeTuple_simple_disjoint Γ l b hb
  let hf := actual_reference_native_finite_area S.reference l
  let e := peripheralCuspClassEquiv Γ l P
  apply T.cut_realizes (orderedReferenceDescriptor S l b hb)
  · exact FiniteCut.MarkedCut.cut_stable Δ κ h.1 h.2.1 h.2.2 hf e
  · exact FiniteCut.MarkedCut.cut_connected Δ κ h.1 h.2.1 h.2.2 hf e
  · have hEuler := FiniteCut.MarkedCut.cut_euler Δ κ h.1 h.2.1 h.2.2 hf e
    have hgen := actual_reference_geometricGenus S.reference l hf P S.pants
    exact hEuler.trans (congrArg (fun t => t + (orderedReferenceDescriptor S l b hb).components)
      hgen)

theorem interior_marked_orbit_exists_unique
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    {Y : BorderedGeometry.{u', v'}}
    (C : CoreCoordinateRealization Y.surface (BorderedWP.markedImage ρ))
    (β : Fin r → Y.curves.Primitive)
    (hi : ∀ i, Y.curves.trace (β i) ⊆ intrinsicInterior Y)
    (hs : ∀ i, SimpleTrace Y (β i))
    (hd : Pairwise (fun i j => Disjoint (Y.curves.trace (β i)) (Y.curves.trace (β j)))) :
    ∃! o : T.Orbit g n r, markedOrderedDescriptor S l (T.cut o)
      (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) := by
  obtain ⟨d,hd',hword⟩ := physical_tuple_reference_cut ρ C β hi hs hd
  obtain ⟨o,ho⟩ := ordered_reference_orbit_realized S l d hd' T
  have hm : markedOrderedDescriptor S l (T.cut o)
      (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) :=
    ⟨d,hd',fun i => congrArg referenceWordClass (hword i),ho⟩
  exact ⟨o,hm,fun p hp => marked_ordered_orbit_unique S l T _ p o hp hm⟩

end WP.V5.GenuineChildCut
