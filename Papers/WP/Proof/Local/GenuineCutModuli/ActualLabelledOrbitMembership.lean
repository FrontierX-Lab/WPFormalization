import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedOrbitRecognition
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowForward
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! The ordered word orbit on one prescribed labelled cut type. -/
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

def orderedReferenceDescriptor (hb : IsSimpleCut Γ b) : MulticurveCutData n r :=
  let h := prescribedNativeTuple_simple_disjoint Γ l b hb
  cutData Δ κ h.1 h.2.1 h.2.2
    (actual_reference_native_finite_area S.reference l) (peripheralCuspClassEquiv Γ l P)

def markedOrderedDescriptor (A : MulticurveCutData n r)
    (x : Fin r → ReferenceWordClass Γ) : Prop :=
  ∃ (d : Fin r → PSLAxis Γ) (hd : IsSimpleCut Γ d),
    (∀ i, referenceWordClass (d i).deck = x i) ∧
    Nonempty ((orderedReferenceDescriptor S l d hd).Isomorphism A)

include W₀

set_option maxHeartbeats 1600000 in
-- The cut labels are transported through the actual automorphism of the reference group.
theorem marked_ordered_descriptor_iff_orbit (A : MulticurveCutData n r)
    (I : (orderedReferenceDescriptor S l b hb).Isomorphism A)
    (x : Fin r → ReferenceWordClass Γ) :
    markedOrderedDescriptor S l A x ↔
      x ∈ MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (b i).deck) := by
  constructor
  · rintro ⟨d, hd, hword, ⟨J⟩⟩
    rw [← funext hword]
    exact (original_reference_orbit_iff_native_cut_isomorphism W₀ S l b d hb hd).mpr
      ⟨I.trans J.symm⟩
  · intro hx
    have hm := hx
    let : (M).inner.Normal := (M).inner_normal
    obtain ⟨j, hj⟩ := hx
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective j
    have he : mappingClassOf P M q = j := hq
    obtain ⟨_, F, _, hAct⟩ := ((M).geometric_mem q.val).mp q.property
    have hw (i : Fin r) : referenceWordClass (q.val (b i).deck) = x i := by
      rw [← markingClassOf_referenceWordClass M q (b i).deck, he]
      exact congrFun hj i
    have hAx (i : Fin r) : IsAxial (q.val (b i).deck : PSL2) := by
      let d := (b i).deck
      have hAxD : IsAxial (d : PSL2) := WP.V5.Local.CuspLabels.axis_isAxial (b i)
      have hNe : (d : PSL2) ≠ 1 := axial_ne_one hAxD
      have hNe' : (q.val d : PSL2) ≠ 1 := fun e => hNe
        (congrArg Subtype.val (q.val.injective ((Subtype.ext e).trans q.val.map_one.symm)))
      have hPar := (S.markingAction.admissible q S.referenceMarking).typePreserving (q.val d)
      change IsParabolicPSL (q.val.symm (q.val d) : PSL2) ↔ _ at hPar
      rw [q.val.symm_apply_apply] at hPar
      have hp := parabolic_iff_not_axial_of_deck Γ _ d.property hNe
      have hp' := parabolic_iff_not_axial_of_deck Γ _ (q.val d).property hNe'
      exact not_iff_not.mp (hp'.symm.trans (hPar.symm.trans hp)) |>.mpr hAxD
    obtain ⟨d, hword, hd⟩ :=
      exists_geometrically_transported_simple_axes Γ Γ b hb q.val F hAct hAx
    have hw' (i : Fin r) : referenceWordClass (d i).deck = x i := by
      rw [hword, hw]
    refine ⟨d, hd, hw', ?_⟩
    rw [← funext hw'] at hm
    obtain ⟨J⟩ := original_native_cut_isomorphism_of_reference_orbit S l b d hb hd hm
    exact ⟨J.symm.trans I⟩

end WP.V5.GenuineChildCut
