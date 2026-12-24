import Papers.WP.Proof.Local.SphereFamilyEndpoint.NativeIdentification
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The calibrated cusp event on one actual WP family. -/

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

namespace WP.V5.Local.CriticalAllWindows

open MeasureTheory Set Filter WP.V5.Local.BallBorel WP.V5.Local.DoubleSurface
open scoped _root_.Topology NNReal ENNReal UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.InvariantLaw
open WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw WP.V5.MeasuredGeometry
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup WP.V5.Stage1.NativeQuotient

/-- On one family of actual WP laws, every cusp occupation probability
has the printed value. Each fixed positive horocycle size separates the laws. -/
theorem joint_occupation_law :
    let C := quotientClassicalGeometry
    ∃ eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup,
        (∀ p, IsSurfaceIRS (eta p) ∧ AnnealedAt B₀ C p.val (unframedQuotientLaw C (eta p)) ∧
          IsUnimodularHyperbolicLaw C (unframedQuotientLaw C (eta p)) ∧ QuenchedAt B₀ C p.val
            (unframedQuotientLaw C (eta p)) ∧
          (∀ L : Measure (HyperbolicClass C), AnnealedAt B₀ C p.val L → L = unframedQuotientLaw
            C (eta p)) ∧
          ∀ b : ℝ, 0<b → b≤2 →
            (unframedQuotientLaw C (eta p)
              (shortParabolicClassEvent C (2*Real.arsinh (b/2)))).toReal =
              b*p.val/(2*Real.pi*(2+p.val))) ∧
        ∀ b : ℝ, 0 < b → b ≤ 2 →
          StrictMono fun p : ParameterLaw.PositiveDensity =>
            (unframedQuotientLaw C (eta p)
              (shortParabolicClassEvent C (2*Real.arsinh (b/2)))).toReal := by
  intro C
  obtain ⟨_, _, h⟩ :=
    exists_unique_actual_wp_local_family A₀ T₀ AC₀ B₀ W₀ μ₀ (markedBoundarySource J₀).slices
  obtain ⟨eta, _, _, hData, _, _, _⟩ := h C
  refine ⟨eta, hData, ?_⟩
  intro b hb hb2 p q hpq
  have hp := p.property
  have hq := q.property
  have hlt : p.val < q.val := hpq
  have hbp := (hData p).2.2.2.2.2 b hb hb2
  have hbq := (hData q).2.2.2.2.2 b hb hb2
  dsimp only
  rw [hbp, hbq]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos := mul_pos (mul_pos hb Real.pi_pos) (sub_pos.mpr hlt)
  linarith only [hpos]

end WP.V5.Local.CriticalAllWindows
