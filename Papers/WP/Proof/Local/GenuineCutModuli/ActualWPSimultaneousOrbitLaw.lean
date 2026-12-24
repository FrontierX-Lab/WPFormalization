import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderProbability
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Local.GenuineCutModuli.ActualAllOrbitCount

/-! One measurable WP count agrees simultaneously with every physical gluing of a fiber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections

open WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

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

open WP.V5.Stage1.CoherentLift

local notation "RG₀" => actualCanonicalWPRestriction I hI

set_option maxHeartbeats 2600000 in
-- The count is defined even before choosing a particular gluing or twist.
theorem canonical_wp_simultaneous_orbit_law
    {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (hk : 1 ≤ k) (s : PositiveOldLengths k)
    {r : ℕ} (a : (T₀).Orbit g (n - k) r) (hr' : 1 ≤ r) (b : ℝ) :
    ∃ count : (G₀).Moduli g (n - k) (markedComplementLengths hn s) → ℝ≥0∞,
      Measurable count ∧
      (∫⁻ Y, count Y ∂markedComplementWP hn s) =
        conditionalComplementOrbitIntegral (T₀) a (show k ≤ n - k by omega) s.val b ∧
      ∀ Y p, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p →
        fixedBorderOrbitSimplexCount (AC) (J₀) o hn p a b = count Y := by
  let st : Stable g (n - k) := by unfold Stable; omega
  let S := (W₀).typeData g (n - k) st
  let L := markedComplementLengths hn s
  let hr : k ≤ n - k := by omega
  let hL := activeBoundaryLengths_nonneg hr s.val (fun i => (s.property i).le)
  let R := S.reference.val
  let l := classicalLift (Deck R) R.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R) R.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R) R.property.2
  obtain ⟨count,hmeas,hint,hcount⟩ := exists_placed_ordered_descriptor_law.{0, 0, 0, 0, 0, 0}
    (W₀) D (T₀) a st (by omega) ⟨0,hr'⟩ hr s.val (fun i => (s.property i).le) l b
  refine ⟨count,hmeas,hint,?_⟩
  intro Y p hread
  obtain ⟨ρ,C,q,hY,_,hmatch⟩ :=
    canonical_wp_ordered_orbit_identity I hI D o hg hn (RG₀) s Y p hread
  let Γ := BorderedWP.markedImage ρ
  let m := classicalLift (Deck Γ) Γ.property.2
  let : DiscreteTopology m.group := classicalLift_discrete (Deck Γ) Γ.property.2
  let : IsCancelSMul m.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let Q := ((J₀).cut o.val p.1 p.2.val p.2.property).piece
    ((pantsOrbitLabelIso (T₀) o).vertexEquiv (0 : Fin (k + 1)))
  have hrw := hcount Y ρ hY m Q.model C
  exact (ordered_direct_count (AC) (J₀) o hn S l ρ (RG₀) m
    ((D.typeSource g (n - k) st).family.action L hL) p C (hmatch l r) a b).trans hrw.symm

end WP.V5.Stage1.LiteralCutTransplant
