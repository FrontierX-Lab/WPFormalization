import Papers.WP.Proof.RandomGeometry.PantsPoissonTheorem
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! All cusp types and the selected systole on the same probability space. -/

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

namespace WP.RandomGeometry

open WP.External WP.Probability MeasureTheory Filter Set
open scoped ENNReal NNReal _root_.Topology

local notation "C₀" => WP.V5.Stage1.CollarLifted.actual_collar_geometry A₀ T₀ AC₀

theorem joint_pants_poisson (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    PantsPoissonConclusion H₀ n :=
  pants_poisson_theorem H₀ T₀ C₀ μ₀ n hn

theorem joint_first_arrival (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (l : ℝ≥0∞) (hl : Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ) / g)) atTop (𝓝 l))
    (k : ∀ g, (G₀).Moduli g (n g) (fun _ => 0) → ℕ)
    (hkmeas : ∀ᶠ g in atTop, Measurable (k g))
    (hkspec : ∀ᶠ g in atTop, ∀ X, IsSystolicTypeSelection H₀ X (k g X)) :
    IsProbabilityMeasure (generalPlanarSystolicJointMeasure jointTheory l) ∧
    LawConverges (fun g => wpProbability (G₀) g (n g))
      (fun g X =>
        (ENNReal.ofReal (Real.sqrt (pantsScale g (n g))) * primitiveMinimumLength H₀ X, k g X))
      (generalPlanarSystolicJointMeasure jointTheory l) id ∧
    ∀ j : ℕ, Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X | k g X = j}) atTop
      (𝓝 (generalPlanarDensityTypeWeight jointTheory l j /
        generalPlanarTotalWeight jointTheory (planarDensitySaddle l))) :=
  primitive_systole_joint_type_limit H₀ T₀ C₀ μ₀ n hn l hl k hkmeas hkspec

end WP.RandomGeometry
