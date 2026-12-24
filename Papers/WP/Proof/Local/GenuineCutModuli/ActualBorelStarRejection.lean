import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelStarPoint

/-! Measurability of the exact bad-pants test, including each individual twist. -/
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


def starOriginalRejection
    (p : FixedBorderPantsPoint o) (S R : ℝ) (l : SL2Lift (sourceDeck ((A).model g n p.1).surface))
    (hx : ∀ j, (H).length (p.2.val j) ≤ S) : Prop :=
  let p₀ := fixedBorderOrderedTuple o p (by omega) S hx
  ∃ i, ¬ originalMovingPantsGood (AC) (J₀) (by omega : 1 ≤ g) p.1 S l R
    ⟨p₀.val.val i,p₀.val.property.2 i⟩

theorem actual_star_rejection_measurable {E : Type*} [MeasurableSpace E]
    (c : M₀ → FixedBorderPantsPoint o)
    (l : ∀ X : (G₀).Moduli g n (fun _ => 0), SL2Lift (sourceDeck ((A).model g n X).surface))
    (hC : MarkedCuffBorelReadout (AC) (B0 := B₀) o hg c l)
    (f : E → M₀) (hf : Measurable f) (S R : ℝ)
    (hlen₀ : ∀ y i, (H).length ((c (f y)).2.val i) ≤ S) :
    MeasurableSet {y |
      starOriginalRejection I hI o hg (c (f y)) S R (l (c (f y)).1) (hlen₀ y)} := by
  classical
  let J := fun _ : Fin k => Icc 0 S
  let T := markedPantsRejectedWindowTest (AC) (J₀) o hg J S R l
  have hm : Measurable (T ∘ c) :=
    (marked_pants_window_tests_measurable (AC) (J₀) o hg c J S R
      (fun _ => measurableSet_Icc) (fun _ => Subset.rfl) l hC).2
  have he : {y | starOriginalRejection I hI o hg (c (f y)) S R (l (c (f y)).1) (hlen₀ y)} =
      ((T ∘ c) ∘ f) ⁻¹' {1} := by
    ext y
    have hlen (i) : (H).length ((c (f y)).2.val i) ∈ J i :=
      ⟨((H).length_pos _).le,hlen₀ y i⟩
    change starOriginalRejection I hI o hg (c (f y)) S R (l (c (f y)).1) (hlen₀ y) ↔ T (c (f y)) = 1
    unfold T markedPantsRejectedWindowTest
    split
    · rename_i hh
      exact ⟨fun _ => rfl,fun _ => hh.2.choose_spec⟩
    · rename_i hh
      exact ⟨fun h => (hh ⟨hlen,hlen₀ y,h⟩).elim,fun h => (zero_ne_one h).elim⟩
  rw [he]
  exact (hm.comp hf) (measurableSet_singleton _)

set_option maxHeartbeats 1500000 in
-- Compare every representative of the same marked class with the prescribed original window.
theorem actual_star_marked_point_sound
    (a : Fin k → PSLAxis (S₀).reference.val)
    (width : M₀ → ℝ) (p : ∀ z, ActualPoint (A) (hc) (β₀) (D₀) (width z))
    (U : ∀ z, OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) (width z) (p z) a)
    (hp : ∀ z, FN.toMarkedClass (U z).marked = z ∧ (p z).1 = (S₀).q z)
    (ρ : FN.MarkedRepresentation (S₀).referencePeripheral) :
    let q := point[p (FN.toMarkedClass ρ)]
    (S₀).moduli (FN.toUnmarkedClass ρ) = q.1 ∧
    ∃ d : PSL2, ∀ i, SameBoundaryDeckClass ((A).model g n q.1).surface
      (((A).model g n q.1).curves.representative
        ((A).primitiveEquiv g n q.1 (q.2.val i))).deck.val
      (d * ρ.val.hom (a i).deck * d⁻¹) := by
  let z := FN.toMarkedClass ρ
  obtain ⟨b,hb⟩ := original_marked_class_same_words (ρ := ρ) (τ := (U z).marked) (hp z).1.symm
  refine ⟨(hp z).2.symm,(U z).conjugator * b⁻¹,?_⟩
  intro i
  have he : (U z).conjugator * b⁻¹ * ρ.val.hom (a i).deck *
      ((U z).conjugator * b⁻¹)⁻¹ = ((U z).axes i).deck.val := by
    rw [(U z).word,(U z).holonomy,hb]
    group
  change SameBoundaryDeckClass ((A).model g n (p z).1).surface
    (((A).model g n (p z).1).curves.representative
      ((A).primitiveEquiv g n (p z).1 (((A).primitiveEquiv g n (p z).1).symm
        ((p z).2.val.val i)))).deck.val _
  rw [he,Equiv.apply_symm_apply]
  exact physical_window_same_deck ((A).model g n (p z).1) ((hc) g n (p z).1)
    ((B₀).regularity g n hs (p z).1)
    (chosenSourceLift ((A).model g n (p z).1).surface) (U z).axes (p z).2.val (U z).native i

end WP.V5.Stage1.LiteralCutTransplant
