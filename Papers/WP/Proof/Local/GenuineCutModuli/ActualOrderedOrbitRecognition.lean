import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientNativeDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness
import Papers.WP.Proof.Local.CuspLabels.Axial

/-! Recognition of each labelled orbit, with no union over the cut descriptors. -/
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

open private original_native_peripheral_pair_of_word from
  Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientNativeDescriptor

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
local notation "η" => prescribedNativeTuple Γ l c
local notation "hκ" => prescribedNativeTuple_simple_disjoint Γ l b hb
local notation "hη" => prescribedNativeTuple_simple_disjoint Γ l c hc'
local notation "hf" => actual_reference_native_finite_area S.reference l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData Δ κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "E" => cutData Δ η (hη).1 (hη).2.1 (hη).2.2 hf β

omit [DiscreteTopology l.group] in
private theorem ordered_word_classes_native (x y : PSLAxis Γ)
    (h : referenceWordClass x.deck = referenceWordClass y.deck) :
    Classes.classOf Δ (nativePrimitiveAxis Γ l x) =
      Classes.classOf Δ (nativePrimitiveAxis Γ l y) := by
  let T := (deckEquiv Δ).symm.trans l.equivalence
  have ht (u : PSLAxis Γ) : T (nativePrimitiveAxis Γ l u).deck = u.deck := by
    change l.equivalence ((deckEquiv Δ).symm
      ((deckEquiv Δ) (l.equivalence.symm u.deck))) = _
    rw [(deckEquiv Δ).symm_apply_apply, l.equivalence.apply_symm_apply]
  apply (Classes.class_eq_iff Δ _ _).mpr
  obtain ⟨d, hd | hd⟩ := (referenceWordClass_eq_iff _ _).mp h
  · refine ⟨T.symm d, Or.inl (T.injective ?_)⟩
    simpa only [map_mul, map_inv, ht, T.apply_symm_apply] using hd
  · refine ⟨T.symm d, Or.inr (T.injective ?_)⟩
    simpa only [map_mul, map_inv, ht, T.apply_symm_apply] using hd

set_option maxHeartbeats 1800000 in
-- Transporting the ordered axes also transports every dependent peripheral label.
theorem original_native_cut_isomorphism_of_reference_orbit
    (h : (fun i => referenceWordClass (c i).deck) ∈
      MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (b i).deck)) :
    Nonempty ((D).Isomorphism E) := by
  let : (M).inner.Normal := (M).inner_normal
  obtain ⟨j, hj⟩ := h
  obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective j
  have he : mappingClassOf P M q = j := hq
  let f := q.val
  obtain ⟨hPer, F, hF, hAct⟩ := ((M).geometric_mem f).mp q.property
  have hw (i : Fin r) :
      referenceWordClass (f (b i).deck) = referenceWordClass (c i).deck := by
    have H := congrFun hj i
    change j • referenceWordClass (b i).deck = referenceWordClass (c i).deck at H
    rw [← he, markingClassOf_referenceWordClass] at H
    exact H
  have hAx (i : Fin r) : BasedCarrier.IsAxial (f (b i).deck : PSL2) := by
    have ha := WP.V5.Local.CuspLabels.axis_isAxial (c i)
    obtain ⟨d, hd | hd⟩ := (referenceWordClass_eq_iff _ _).mp (hw i).symm
    · rw [hd]
      exact WP.V5.Local.CuspLabels.isAxial_conjugate ha d
    · rw [hd]
      exact WP.V5.Local.CuspLabels.isAxial_conjugate (WP.V5.Local.CuspLabels.isAxial_inv ha) d
  obtain ⟨a, hword, ha⟩ :=
    exists_geometrically_transported_simple_axes Γ Γ b hb f F hAct hAx
  have I := nonempty_original_native_cut_isomorphism_of_marking Γ Γ b a hb ha l l
    hf hf β β f hword S.reference.property.2 F hF hAct
      (fun j => original_native_peripheral_pair_of_word Γ Γ l l P P f j ((β) j) rfl (hPer j))
  have hEq : prescribedNativeTuple Γ l a = η := by
    funext i
    apply ordered_word_classes_native S l (a i) (c i)
    rw [hword]
    exact hw i
  simpa only [hEq] using I

include W₀ in
theorem original_reference_orbit_iff_native_cut_isomorphism :
    (fun i => referenceWordClass (c i).deck) ∈
        MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (b i).deck) ↔
      Nonempty ((D).Isomorphism E) := by
  refine ⟨original_native_cut_isomorphism_of_reference_orbit S l b c hb hc', ?_⟩
  rintro ⟨iso⟩
  obtain ⟨k, hk⟩ :=
    original_reference_tuples_same_orbit_of_native_cut_isomorphism W₀ S l b c hb hc' iso
  exact ⟨k, funext hk⟩

end WP.V5.GenuineChildCut
