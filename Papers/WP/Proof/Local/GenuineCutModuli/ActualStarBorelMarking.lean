import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarPhysicalCover

/-! A Borel representative whose holonomy words live on the given original WP surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.RandomGeometry WP.V5.SourceCuspLabels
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


open WP.V5.Local.BorderedWP (actualZeroSliceIdentification cofiniteCoordinatesOfActualZeroSlice)
open WP.V5.Stage1.NativeQuotient

local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I hI

set_option maxHeartbeats 1700000 in
-- Preserve exactly the same marked choice as the canonical zero slice and signed cusp atlas.
theorem actual_wp_original_borel_marking {g n : ℕ} (st : Stable g n) :
    let S := (W₀).typeData g n st
    ∃ σ : (G₀).Moduli g n (fun _ => 0) → FN.MarkedRepresentation S.referencePeripheral,
      Measurable σ ∧ ∀ X, S.moduli (FN.toUnmarkedClass (σ X)) = X ∧
        ∃ d : Deck S.reference.val ≃* Deck ((B₀).group g n st X),
          (∀ a, (d a : PSL2) = (σ X).val.hom a) ∧
          ∀ j, d (S.referencePeripheral.generator j) =
            ((S.sourceCusps X).peripheral.generator j) := by
  intro S₀
  let R := actualWPReference g n st
  let P := actualWPPeripheral g n st
  let L : Fin n → ℝ := fun _ => 0
  let hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let hs := hSource.choose_spec.choose_spec.2.1
  let hC := hSource.choose_spec.choose_spec.2.2
  let F₀ := actualWPStableFN g n st L hL
  let F := cofiniteCoordinatesOfActualZeroSlice F₀
  let z := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv
  let e₀ := actualWPStableModuliEquiv g n L st hL
  let d := e₀.trans z
  let e := d.symm
  let S := actual_wp_source_bundle_of_cohomological_comparison I hI
  let model (x : actualWPModuli g n L) :=
    actualCofiniteQuotientSource (cofiniteMarkedImage (s x)) (C x)
  have hGroup (x : actualWPModuli g n L) : S.group g n st x = FN.markedImage (s x) := by
    have hModel : (A).model g n x = model x := by
      change (actualWPCofiniteCurveData g n).model x = model x
      unfold actualWPCofiniteCurveData
      rw [dite_eq_left st]
      rfl
    have hCongr {B₁ B₂ : BorderedGeometry.{0, 0}} (he : B₁ = B₂)
        (h₁ : DeckRegularity B₁.surface) (h₂ : DeckRegularity B₂.surface) :
        sourceGroup B₁.surface h₁ = sourceGroup B₂.surface h₂ := by
      cases he
      rfl
    exact (hCongr hModel (S.regularity g n st x)
      (actualCofiniteQuotientSource_regularity (cofiniteMarkedImage (s x)) (C x))).trans
      (actualCofiniteQuotientSource_group (cofiniteMarkedImage (s x)) (C x) _)
  let C' (x : actualWPModuli g n L) : LabelledCuspGeometry (S.group g n st x) n :=
    (hGroup x).symm ▸ C x
  let ρ₀ := original_cofinite_reference_inclusion P
  have hPos (j : Fin n) : PositiveParabolicPSL (ρ₀.val.hom (P.generator j)) :=
    actualWPPeripheral_positive g n st j
  refine ⟨s,hSource.choose_spec.choose_spec.1,fun x => ⟨?_,?_⟩⟩
  · change e (FN.toUnmarkedClass (s x)) = x
    exact (congrArg e (hs x)).trans (d.symm_apply_apply x)
  have hPeriph : (C x).peripheral = markedImagePeripheral (s x) :=
    actual_signed_marked_cusp_peripheral_eq_of_positive (s x) (C x) (hC x) (fun j =>
      actual_positive_peripheral_orientation_on_marked_FN F ρ₀ j (hPos j) (s x))
  have hCongr {Γ : SurfaceGroup} (eq : Γ = FN.markedImage (s x)) :
      ∃ f : Deck R.val ≃* Deck Γ, (∀ a, (f a : PSL2) = (s x).val.hom a) ∧
        ∀ j, f (P.generator j) =
          (eq.symm ▸ C x : LabelledCuspGeometry Γ n).peripheral.generator j := by
    subst Γ
    refine ⟨markedImageDeckEquiv (s x),fun _ => rfl,?_⟩
    intro j
    exact congrArg (fun a => a.generator j) hPeriph.symm
  exact hCongr (hGroup x)

end WP.V5.GenuineChildCut
