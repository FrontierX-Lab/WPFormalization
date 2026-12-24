import Papers.WP.Proof.Local.GenuineCutModuli.ActualSameMarkedDeck
import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelFixedGluing

/-! The original physical window and rejection tests agree even at orbifold points. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z


open WP.V5.Local.CoreEndsDictionary
variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

variable {g n k : ℕ} (o : PantsStarOrbit (actualCanonicalWPMulticurveTopology I hI) g n k)
  (hg : 2 ≤ g)
local notation "hs" => (show Stable g n by have := hg; unfold Stable; omega)
local notation "hc" => (AC).complete_domain
local notation "D₀" => (T₀).cut o.val
local notation "β₀" => actualCanonicalWPWindowCuspLabels I hI g n hs
local notation "S₀" => (W₀).typeData g n hs
local notation "WPPoint" w:max => ActualPoint (A) (hc) (β₀) (D₀) w

open WP.V5.Local.BasedCarrier
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I hI
local notation "M₀" => MarkedClass (S₀).referencePeripheral
local notation "point[" p "]" =>
  (⟨(p).1,((A).primitiveEquiv g n (p).1).symm ∘ (p).2.val.val,
    (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val (p).1 (p).2.val).mp
      (p).2.property⟩ : FixedBorderPantsPoint o)

open WP.V5.Critical.DisjointPants WP.V5.Stage1.MovingEdgeBoundaryCost
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.OriginalIntersections

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel

local notation "Λ[" p "]" => (B₀).group g n hs (p).1
local notation "Tr[" w "," p "," a "]" =>
  OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) w p a

set_option maxHeartbeats 1500000 in
-- Read each original waist, including the exact physical good-pants predicate.
theorem actual_star_physical_window
    (a : Fin k → PSLAxis (S₀).reference.val) {w : ℝ} (p : WPPoint w) (U : Tr[w,p,a])
    (S R : ℝ) (l : ∀ X : (G₀).Moduli g n (fun _ => 0),
      SL2Lift (sourceDeck ((A).model g n X).surface)) :
    let x := point[p]
    (∀ i, (H).length (x.2.val i) = pslWaistLength (U.axes i).deck) ∧
    ∀ h : ∀ i, (H).length (x.2.val i) ≤ S,
      starOriginalRejection I hI o hg x S R (l x.1) h ↔
        ∃ i, ((Λ[p]),((U.axes i).deck : PSL2)) ∉ nativeGoodPantsEvent S R univ := by
  let x := point[p]
  have hRead (i : Fin k) :
      originalCurveOfNative (AC) hs p.1 (B₀) (l p.1)
        ⟨_,star_axial_primitive (U.axes i)⟩ = x.2.val i := by
    exact star_original_curve_of_native (AC) hs p.1 (B₀) (l p.1) _
      (p.2.val.val i) (physical_window_same_deck ((A).model g n p.1) ((hc) g n p.1)
        ((B₀).regularity g n hs p.1)
        (chosenSourceLift ((A).model g n p.1).surface) U.axes p.2.val U.native i)
  constructor
  · intro i
    exact (congrArg (H).length (hRead i).symm).trans
      (originalCurveOfNative_length (AC) hs p.1 (B₀) (l p.1) ⟨_,star_axial_primitive (U.axes i)⟩)
  intro h
  let p₀ := fixedBorderOrderedTuple o x (by omega) S h
  apply exists_congr
  intro i
  apply not_congr
  have he := nativeGoodPantsEvent_iff_original (AC) (J₀) hs (by omega) x.1 (B₀)
    (l x.1) S R univ ((U.axes i).deck : PSL2)
  constructor
  · intro ht
    apply he.mpr
    refine ⟨star_axial_primitive (U.axes i),?_⟩
    rw [hRead i]
    exact (mem_originalMovingGoodBin (AC) (J₀) (by omega) x.1 S (l x.1) R univ (p₀.val.val i)).mpr
      ⟨mem_univ _,p₀.val.property.2 i,ht⟩
  intro ht
  obtain ⟨ha,hg'⟩ := he.mp ht
  rw [hRead i] at hg'
  exact ((mem_originalMovingGoodBin (AC) (J₀) (by omega) x.1 S (l x.1) R univ _).mp hg').2.2

set_option maxHeartbeats 1800000 in
-- No freeness, asymmetry or generic-length assumption is required.
theorem actual_star_rejection_equal
    (a : Fin k → PSLAxis (S₀).reference.val) {w v : ℝ} (p : WPPoint w) (q : WPPoint v)
    (U : Tr[w,p,a]) (V : Tr[v,q,a])
    (h : FN.toMarkedClass U.marked = FN.toMarkedClass V.marked)
    (J : Fin k → Set ℝ) (S R : ℝ) (l : ∀ X : (G₀).Moduli g n (fun _ => 0),
      SL2Lift (sourceDeck ((A).model g n X).surface)) :
    markedPantsWindowTest o J point[p] = markedPantsWindowTest o J point[q] ∧
    markedPantsRejectedWindowTest (AC) (J₀) o hg J S R l point[p] =
      markedPantsRejectedWindowTest (AC) (J₀) o hg J S R l point[q] := by
  classical
  obtain ⟨E,j,he⟩ := actual_star_same_marking I hI o hg a p q U V h
  obtain ⟨hp,hp'⟩ := actual_star_physical_window I hI o hg a p U S R l
  obtain ⟨hq,hq'⟩ := actual_star_physical_window I hI o hg a q V S R l
  have hl (i) : (H).length (point[p].2.val i) = (H).length (point[q].2.val i) := by
    rw [hp,hq,← he i]
    exact (pslWaistLength_isometricDeckEquiv j _ (star_axial_primitive (U.axes i)).2).symm
  have hn (i) :
      ((Λ[p]),((U.axes i).deck : PSL2)) ∈ nativeGoodPantsEvent S R univ ↔
      ((Λ[q]),((V.axes i).deck : PSL2)) ∈ nativeGoodPantsEvent S R univ := by
    rw [← he i]
    exact (nativeGoodPantsEvent_isometry j (l p.1) (l q.1) _ S R).symm
  have hEq : (∃ h : ∀ i, (H).length (point[p].2.val i) ≤ S,
      starOriginalRejection I hI o hg point[p] S R (l p.1) h) ↔
      ∃ h : ∀ i, (H).length (point[q].2.val i) ≤ S,
      starOriginalRejection I hI o hg point[q] S R (l q.1) h := by
    constructor
    · rintro ⟨hh,ht⟩
      obtain ⟨i,hi⟩ := (hp' hh).mp ht
      exact ⟨fun i => (hl i).symm.trans_le (hh i),(hq' _).mpr ⟨i,mt (hn i).mpr hi⟩⟩
    rintro ⟨hh,ht⟩
    obtain ⟨i,hi⟩ := (hq' hh).mp ht
    exact ⟨fun i => (hl i).trans_le (hh i),(hp' _).mpr ⟨i,mt (hn i).mp hi⟩⟩
  have hJ : (∀ i, (H).length (point[p].2.val i) ∈ J i) ↔
      ∀ i, (H).length (point[q].2.val i) ∈ J i := forall_congr' fun i => by rw [hl i]
  unfold markedPantsWindowTest markedPantsRejectedWindowTest
  exact ⟨if_congr hJ rfl rfl,if_congr (and_congr hJ hEq) rfl rfl⟩

end WP.V5.Stage1.LiteralCutTransplant
