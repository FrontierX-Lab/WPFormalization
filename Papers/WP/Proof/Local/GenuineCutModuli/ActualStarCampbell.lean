import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelFixedGluing
import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedCoverCampbell

/-! Measure of all the original ordered tuples, with an explicit representative in the cover. -/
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

local notation "Ω[" X "]" =>
  {κ : Fin k → (H).Primitive g n X // (T₀).orbitMem o.val X κ}

set_option maxHeartbeats 2500000 in
-- Use a single real window to identify the reference shape, then sum the full original fibre.
theorem actual_star_cover_campbell
    (a : Fin k → PSLAxis (S₀).reference.val) (ha : IsSimpleCut (S₀).reference.val a)
    {w : ℝ} (p : WPPoint w) (U : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) w p a) :
    let S := S₀
    let b := fun i => (a i).deck
    ∃ π : FixedBorderPantsPoint o → ReferenceOrderedCutCover S b,
      (∀ q, ∃ (v : ℝ) (r : WPPoint v)
          (V : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) v r a),
        q = point[r] ∧ π q = markedToReferenceOrderedCutCover S b (FN.toMarkedClass V.marked)) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        Measurable (fun X => ∑' κ : Ω[X], f (π ⟨X,κ⟩)) ∧
        (∫⁻ X, ∑' κ : Ω[X], f (π ⟨X,κ⟩) ∂(G₀).wpMeasure g n (fun _ => 0)) =
          ∫⁻ z, f z ∂referenceOrderedCutWP S b := by
  classical
  let R := (S₀).reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hβ : SourceLabelsAgree (A) (hc) (β₀) (W₀) hs := by
    obtain ⟨β,hβ⟩ := exists_actual_source_cusp_labels (A) (hc) (W₀) g n hs
    rwa [←original_star_window_labels I hI hg β hβ]
  obtain ⟨J⟩ := nonempty_original_ambient_native_descriptor_isomorphism (A) (hc) (W₀) hs p.1
    (β₀) hβ l a ha U.axes U.simple U.deckEquiv U.word U.planeMap U.isotopic
    U.equivariant U.peripheral
  have hD := original_ambient_descriptor_eq_of_nativeTuple (A) (hc) hs p.1 (β₀) p.2.val
    U.axes U.simple U.native
  obtain ⟨d⟩ := p.2.property
  let B := J.trans (Eq.rec (motive := fun D' _ => D'.Isomorphism (D₀)) d hD)
  let Ω := fun X => {κ : Fin k → (H).Primitive g n X | (T₀).orbitMem o.val X κ}
  have hIn (X) (κ : Ω X) : ∃ (L : ℝ) (ω : Window ((A).model g n X) k L),
      ((A).primitiveEquiv g n X).symm ∘ ω.val = κ.val ∧
      Nonempty ((descriptor ((A).model g n X) ((hc) g n X)
        (chosenSourceLift ((A).model g n X).surface) ((β₀) X) ω).Isomorphism (D₀)) := by
    let L := ∑ i, |(H).length (κ.val i)|
    have hb (i) : (H).length (κ.val i) ≤ L :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j => |(H).length (κ.val j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    let v : Window ((A).model g n X) k L :=
      ⟨κ.val,κ.property.1,κ.property.2.1,κ.property.2.2.1,hb⟩
    exact ⟨L,v,rfl,(actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val X v).mpr
      κ.property⟩
  obtain ⟨π,hπ,hInt⟩ :=
    full_ordered_cover_campbell (A) (hc) (W₀) hs l a ha (β₀) hβ (D₀) B Ω hIn
      (fun X _ v => (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val X v).mp)
  let forget : FixedBorderPantsPoint o → Σ X, Fin k → (H).Primitive g n X :=
    fun q => ⟨q.1,q.2.val⟩
  have hi : Injective forget := by
    rintro ⟨X,κ,hκ⟩ ⟨Y,η,hη⟩ h
    change (⟨X,κ⟩ : Σ Z, Fin k → (H).Primitive g n Z) = ⟨Y,η⟩ at h
    cases h
    rfl
  refine ⟨fun q => π q.1 q.2,?_,hInt⟩
  rintro ⟨X,κ⟩
  obtain ⟨v,r,V,he,hV⟩ := hπ X κ
  exact ⟨v,r,V,hi he.symm,hV⟩

end WP.V5.Stage1.LiteralCutTransplant
