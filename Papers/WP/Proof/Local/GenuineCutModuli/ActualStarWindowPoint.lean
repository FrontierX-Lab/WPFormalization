import Papers.WP.Proof.Local.GenuineCutModuli.ActualGluedStarWaistDeck
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry

/-! The original fixed-border point corresponding to a labelled physical window. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

theorem original_star_window_labels
    (β : ∀ X : (G₀).Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift ((A).model g n X).surface).group)
    (hβ : SourceLabelsAgree (A) (hc) β (W₀) hs) : β = β₀ := by
  funext X
  ext j
  exact original_sourceCusp_label_eq_peripheralCuspClass (A) (hc) (W₀) hs β hβ X j

set_option maxHeartbeats 1500000 in
-- Compare the original window, its actual primitives and the marked class in one chart.
theorem original_star_window_physical
    (F : PhysicalMarkedPantsFN (AC) (W₀) (k := k) (n := n) hg)
    (s : PositiveOldLengths k) (t : MarkedTwists s)
    {w : ℝ} (p : WPPoint w)
    (U : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) w p
      (fun i => F.pants.axis (F.slots i)))
    (hx : s = actualLengths (A) (hc) (β₀) (D₀) w p)
    (hl : ∀ i, (F.fn.chart (FN.toMarkedClass U.marked)).val.1 (F.slots i) = s.val i)
    (ht : ∀ i, (F.fn.chart (FN.toMarkedClass U.marked)).val.2 (F.slots i) = t.val i)
    (hp : (S₀).moduli (FN.toUnmarkedClass U.marked) = p.1) :
    ∃ (q : FixedBorderPantsPoint o), q.1 = p.1 ∧
      q = ⟨p.1,((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val,
        (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp
          p.2.property⟩ ∧
      ReadsPhysicalMarkedPantsFN (AC) (W₀) o hg F s t q := by
  let q : FixedBorderPantsPoint o :=
    ⟨p.1,((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val,
      (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp p.2.property⟩
  refine ⟨q,rfl,rfl,?_⟩
  refine ⟨fun i => ?_,U.marked,U.conjugator,hp,fun i => ⟨hl i,ht i,?_⟩⟩
  · exact congrArg (fun z : PositiveLengths k => z.val i) hx.symm
  · rw [←U.holonomy,←U.word]
    exact physical_window_same_deck ((A).model g n p.1) ((hc) g n p.1)
      ((actual_wp_source_bundle_of_cohomological_comparison I hI).regularity g n hs p.1)
      (chosenSourceLift ((A).model g n p.1).surface) U.axes p.2.val U.native i

end WP.V5.Stage1.LiteralCutTransplant
