import Papers.WP.Proof.Local.ActualCutoffAnchors
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalLimitGreenLevels

/-! The physical anchored inequality implies the Green level bound at every pole. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.BadCapMultiplicity

set_option maxHeartbeats 3600000 in
-- The surface lifts and their local metric instances are reduced at every pole.
/-- The level-area bound for each normalized Green function on a precompact domain.
The threshold is chosen before the domain, function and level. -/
theorem joint_green_superlevels (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
        ∀ᵐ Γ ∂η, ∀ x : ℍ,
          let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
          let _ := CoherentLift.lift_discrete (Deck Γ) l
          let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let _ := CoherentLift.lift_free (Deck Γ) l
          let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
          let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
          let κ := anchoredIsoperimetricCoefficient h
          ∃ V : ℝ, 1 ≤ V ∧
            ∀ U : Set Q, IsOpen U → IsConnected U → IsCompact (closure U) → π x ∈ U →
              ∀ u : Q → ℝ, ContinuousOn u (closure U \ {π x}) →
              (∀ p ∈ frontier U, u p = 0) →
              (∃ B : ℝ, ∀ᶠ p in 𝓝[≠] (π x), |u p - actualGreenLogPole l.group (π x) p| ≤ B) →
              ∀ hHarm : ∀ z : ℍ, π z ∈ U \ {π x} →
                HarmonicAt (realComplexLift l.group u) (z : ℂ),
              HasGreenUnitSource l.group U (π x) u hHarm →
              ∀ t : ℝ, 0 < t → greenSuperlevelArea l.group U (π x) u t ≤ max V (κ^2*t)⁻¹ := by
  have hExists := joint_anchored_isoperimetry lam hlam
  obtain ⟨η,hP,hIRS,hA,hQ,_,hIso⟩ := hExists
  refine ⟨η,hP,hIRS,hA,hQ,?_⟩
  intro h hh hUpper
  filter_upwards [hIso h hh hUpper] with Γ hΓ
  intro x l Q π κ
  let _ := CoherentLift.lift_discrete (Deck Γ) l
  let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨V,hV,hBound⟩ := hΓ x
  have hκ : 0 < κ := by
    unfold κ anchoredIsoperimetricCoefficient
    positivity
  refine ⟨V,hV,?_⟩
  intro U hOpen hConnected hComp hx u hCont hBoundary hNorm hHarm hUnit t ht
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConnected.isPreconnected
  have hPole := actual_green_field_tendsto_of_normalized_pole l.group (π x) u hNorm
  exact actual_green_superlevel_bound_of_unit_source l.group U hOpen hComp (π x) hx u hCont
    hBoundary hPole hHarm hUnit V κ (zero_lt_one.trans_le hV) hκ hBound t ht

end WP.V5.Local.ConformalWitness.AnchoredHull
