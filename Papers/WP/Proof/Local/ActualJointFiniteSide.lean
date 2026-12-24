import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledNativePlanarTopology
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! A unique finite side with its actual cusp count on every simple waist of the limit. -/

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

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.StandardOrientable
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

theorem joint_finite_planar_side
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ μ : Measure SurfaceGroup,
      IsProbabilityMeasure μ ∧ IsSurfaceIRS μ ∧
      AnnealedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        μ) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        μ) ∧
      ∀ᵐ Γ ∂μ,
        (∀ (K : Set (OrbitSurface Γ)), IsCompact K →
          ∀ (B : Set K) (g b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B g b) → g = 0) ∧
        area Γ univ = ⊤ ∧
        ∀ l : SL2Lift (Deck Γ),
          let := CoherentLift.lift_discrete (Deck Γ) l
          let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let := CoherentLift.lift_free (Deck Γ) l
          ∀ c : Classes.Primitive l.group,
            InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
              (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
            let π₁ := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
            let vol := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
            ∃ z : ℍ, π₁ z ∉ Classes.trace l.group c ∧
              let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π₁ z)
              let J := pieceGroup l.group {c} z
              let k := Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J)
              vol V ≠ ⊤ ∧ 2 ≤ k ∧
                (vol V).toReal = 2 * Real.pi * ((k : ℝ) - 1) ∧
                ∀ y ∉ Classes.trace l.group c,
                  vol (connectedComponentIn (Classes.trace l.group c)ᶜ y) ≠ ⊤ →
                    connectedComponentIn (Classes.trace l.group c)ᶜ y = V := by
  obtain ⟨μ, hProb, hIRS, hAnn, hQue, hLaw⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A₀ T₀ AC₀ B₀ W₀ μ₀
      (markedBoundarySource J₀).slices lam hlam
  refine ⟨μ, hProb, hIRS, hAnn, hQue, ?_⟩
  filter_upwards [hLaw] with Γ h
  refine ⟨h.1, h.2.1, ?_⟩
  intro l _ _ _ c hs
  obtain ⟨U, ⟨hFin, q, hq, rfl⟩, _⟩ := h.2.2 l c hs
  obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
  have hArea := (actual_lift_total_area Γ l).trans h.2.1
  have hPlanQ := coherent_lift_compact_pairs_planar Γ l h.1
  obtain ⟨hExact, hCount⟩ :=
    actual_finite_planar_waist_cap_area_and_cusp_count l.group c z hq hs hArea hFin hPlanQ
  exact ⟨z, hq, hFin, hCount, hExact, fun y hy hyFin =>
    actual_simple_waist_finite_side_unique l.group c hs hArea y
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) hy hq hyFin hFin⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
