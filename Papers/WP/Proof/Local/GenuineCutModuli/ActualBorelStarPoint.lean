import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelComplement

/-! Read the original native waist words on the actual canonical WP family. -/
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

set_option maxHeartbeats 1200000 in
-- The Borel map is the same pointwise section for every lift and every waist.
theorem original_window_point_borel
    (a : Fin k → PSLAxis (S₀).reference.val)
    (width : M₀ → ℝ) (p : ∀ z, ActualPoint (A) (hc) (β₀) (D₀) (width z))
    (U : ∀ z, OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) (width z) (p z) a)
    (hp : ∀ z, FN.toMarkedClass (U z).marked = z ∧ (p z).1 = (S₀).q z)
    (hM : ∀ i, Measurable (fun z => ((U z).axes i).deck.val))
    (l : ∀ X : (G₀).Moduli g n (fun _ => 0), SL2Lift (sourceDeck ((A).model g n X).surface)) :
    MarkedCuffBorelReadout (AC) (B0 := B₀) o hg (fun z => point[p z]) l := by
  intro i
  refine ⟨fun z => ((U z).axes i).deck.val,?_,?_⟩
  · have hm : Measurable (fun z => (p z).1) :=
      (funext (fun z => (hp z).2)).symm ▸ (S₀).q_measurable
    have hb : Measurable (fun z => (B₀).group g n hs (p z).1) :=
      (((B₀).measurableGroup g n hs).comp hm).subtype_mk
    exact hb.prodMk (hM i)
  intro z
  refine ⟨star_axial_primitive ((U z).axes i),?_⟩
  exact star_original_curve_of_native (AC) hs (p z).1 (B₀) (l (p z).1) _
    ((p z).2.val.val i) (physical_window_same_deck ((A).model g n (p z).1) ((hc) g n (p z).1)
      ((B₀).regularity g n hs (p z).1)
      (chosenSourceLift ((A).model g n (p z).1).surface) (U z).axes (p z).2.val (U z).native i)

theorem original_marked_class_same_words {R : CofiniteSurfaceGroup} {m : ℕ}
    {P : PeripheralSystem R.val m} {ρ τ : FN.MarkedRepresentation P}
    (h : FN.toMarkedClass ρ = FN.toMarkedClass τ) :
    ∃ f : PSL2, ∀ a, τ.val.hom a = f⁻¹ * ρ.val.hom a * f := by
  have he : Equivalence (fun x y : FN.MarkedRepresentation P =>
      FN.RepresentationConjugate x.val y.val) := by
    constructor
    · exact fun x => ⟨1,fun a => by simp⟩
    · rintro x y ⟨f,hf⟩
      exact ⟨f⁻¹,fun a => by rw [hf]; group⟩
    · rintro x y z ⟨f,hf⟩ ⟨t,ht⟩
      exact ⟨f * t,fun a => by rw [ht,hf]; group⟩
  exact he.eqvGen_iff.mp (Quot.eqvGen_exact h)

end WP.V5.Stage1.LiteralCutTransplant
