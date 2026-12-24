import Papers.WP.Proof.Local.GenuineCutModuli.ActualAllOrbitCount

/-! Both relative integral fields of the fixed-border source on all canonical ordered cuts. -/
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

set_option maxHeartbeats 2600000 in
-- Use the original WP complement readout at every base point, including the empty tuple.
theorem canonical_wp_all_relative_orbit_laws
    {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (RG : MulticurveRestrictionGeometry (G₀) (H) (T₀))
    (hk : 1 ≤ k) (s : PositiveOldLengths k)
    (glue : (G₀).Moduli g (n - k) (markedComplementLengths hn s) → FixedBorderPantsPoint o)
    (hread : ∀ Y, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y (glue Y))
    {r : ℕ} (a : (T₀).Orbit g (n - k) r) (b : ℝ) :
    Measurable (fun Y => fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue Y) a b) ∧
    (0 ≤ b → (∫⁻ Y, fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue Y) a b
      ∂markedComplementWP hn s) =
      conditionalComplementOrbitIntegral (T₀) a (show k ≤ n - k by omega) s.val b) := by
  by_cases h : r = 0
  · subst r
    exact fixed_border_empty_orbit_law (AC) (J₀) o hg hn hk s glue a b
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
    (W₀) D (T₀) a st (by omega) ⟨0,by omega⟩ hr s.val (fun i => (s.property i).le) l b
  have heq : (fun Y => fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue Y) a b) = count := by
    funext Y
    obtain ⟨ρ,C,q,hY,_,hmatch⟩ :=
      canonical_wp_ordered_orbit_identity I hI D o hg hn RG s Y (glue Y) (hread Y)
    let Γ := BorderedWP.markedImage ρ
    let m := classicalLift (Deck Γ) Γ.property.2
    let : DiscreteTopology m.group := classicalLift_discrete (Deck Γ) Γ.property.2
    let : IsCancelSMul m.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
    let Q := ((J₀).cut o.val (glue Y).1 (glue Y).2.val (glue Y).2.property).piece
      ((pantsOrbitLabelIso (T₀) o).vertexEquiv (0 : Fin (k + 1)))
    have hrw := hcount Y ρ hY m Q.model C
    exact (ordered_direct_count (AC) (J₀) o hn S l ρ RG m
      ((D.typeSource g (n - k) st).family.action L hL) (glue Y) C (hmatch l r) a b).trans hrw.symm
  rw [heq]
  exact ⟨hmeas,fun _ => hint⟩

end WP.V5.Stage1.LiteralCutTransplant
