import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.CanonicalActualPairWP
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairRootedBound
import Papers.WP.Proof.Local.EnclosingCarrierRecord.OverlapPool
import Papers.WP.Proof.Local.OverlapTupleTransport.PairCount
import Papers.WP.Proof.Local.OverlapStatistic.Integral
import Papers.WP.Proof.Local.OverlapNormalized.WindowTests
import Papers.WP.Proof.Local.FrameHaar.Geometry
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The rooted variation estimate and the enclosing union on the same WP surface. -/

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

namespace WP.V5.NSSecond


open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundedCodes WP.V5.CutFullSupport WP.V5.CutComponentFamily WP.V5.CarrierRootedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.V5.Stage1.BoundedCarrierCount WP.Geometry.HyperbolicCusps WP.V5.Stage1.OverlapCover

open WP.V5.Stage1.OverlapSpatial
open WP.V5.Stage1.JointTopology WP.V5.Stage1.EnclosingRecord WP.V5.Stage1.OverlapNormalized

open Classical in
theorem joint_pair_rooted_bound
    (T ell U : ℝ) (hT : 0 ≤ T) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 3 ≤ N ∧ ∀ (g n : ℕ) (_hst : WP.Stable g n), N ≤ g →
      (n : ℝ) / (g : ℝ) ∈ Icc ell U →
      ∃ (SP : ∀ X : (G₀).Moduli g n (fun _ => 0), SupportingPieceClassics ((A₀).model g n X)
        ((AC₀).complete_domain g n X))
        (J : ∀ X, IntersectingPair ((A₀).model g n X) →
          CarrierImage ((A₀).model g n X) ((AC₀).complete_domain g n X) (SP X)),
        (∀ X (p : IntersectingPair ((A₀).model g n X)),
          let L := ((A₀).model g n X).curves.length p.val.1.val +
            ((A₀).model g n X).curves.length p.val.2.val
          ∃ Q : SupportingPieceData ((A₀).model g n X) {p.val.1.val, p.val.2.val},
            Q.piece.point '' intrinsicInterior Q.piece.model = (J X p).val ∧
            Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2 * L) ∧
            boundaryLength Q.piece.boundary ≤ 2 * L) ∧
        ∀ (f q : ℝ → ℝ) (b₀ b₁ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ → Measurable f → Measurable q →
          (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
          let R := fun (φ : ℝ → ℝ) (X : (G₀).Moduli g n (fun _ => 0)) =>
            pairCarrierFibreMoment ((A₀).model g n X) ((AC₀).complete_domain g n X) (SP X) (J X)
              f q T φ
          (∀ X, R id X = intersectingPairSum ((A₀).model g n X) f q T) ∧
          Measurable (R id) ∧ Integrable (R id) (wpProbability (G₀) g n) ∧
          (∫⁻ X, ENNReal.ofReal (R abs X) ∂wpProbability (G₀) g n) ≤
            ENNReal.ofReal (C * b₀ * b₁ * (g : ℝ)) ∧
          (∫⁻ X, ENNReal.ofReal (R abs X / (g : ℝ) ^ 2) ∂wpProbability (G₀) g n) ≤
            ENNReal.ofReal (C * b₀ * b₁ / (g : ℝ)) :=
  actual_native_pair_rooted_wp_bound A₀ T₀ (AC₀).complete_domain W₀
    (markedBoundarySource J₀).slices T ell U hT hell hLU

open Classical in
theorem joint_union_bounds
    (g n : ℕ) (hst : WP.Stable g n) (X : (G₀).Moduli g n (fun _ => 0))
    (s t : Finset ((A₀).model g n X).curves.Primitive) (Ps : SupportingPieceData ((A₀).model g n
      X) s) (Pt : SupportingPieceData ((A₀).model g n X) t)
    (hs : IsPreconnected (carrier ((A₀).model g n X) s)) (ht : IsPreconnected (carrier
      ((A₀).model g n X) t))
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬ SimpleTrace ((A₀).model g n X) γ)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty)
    (Lambda0 : ℝ) (hLs : (∑ γ ∈ s, ((A₀).model g n X).curves.length γ) ≤ Lambda0)
    (hLt : (∑ γ ∈ t, ((A₀).model g n X).curves.length γ) ≤ Lambda0) :
    ∃ Pu : SupportingPieceData ((A₀).model g n X) (s ∪ t),
      ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∪
        (Pt.piece.point '' intrinsicInterior Pt.piece.model)) ⊆
          Pu.piece.point '' intrinsicInterior Pu.piece.model ∧
      IsConnected (Pu.piece.point '' intrinsicInterior Pu.piece.model) ∧
      Pu.piece.model.surface.area univ ≤ ENNReal.ofReal (4 * Lambda0) ∧
      boundaryLength Pu.piece.boundary ≤ 4 * Lambda0 ∧
      0 < Pu.piece.model.negativeEuler ∧
      carrierType Pu.piece.model ∈ typeBox (4 * Lambda0) ∧
      2 * Pu.piece.model.genus + Pu.piece.model.cusps + Pu.piece.model.boundaries ≤
        eulerCap (4 * Lambda0) + 2 :=
  WP.V5.Stage1.OverlapUnion.actual_overlap_union_bounded
    ((A₀).model g n X) ((AC₀).complete_domain g n X) (chosenWPLift W₀ g n hst X)
    s t Ps Pt hs ht hNon hOver Lambda0 hLs hLt

open Classical in
theorem joint_union_pool
    (g n : ℕ) (hst : WP.Stable g n) (X : (G₀).Moduli g n (fun _ => 0))
    (SP : SupportingPieceClassics ((A₀).model g n X) ((AC₀).complete_domain g n X))
    (s t : Finset ((A₀).model g n X).curves.Primitive) (Ps : SupportingPieceData ((A₀).model g n
      X) s) (Pt : SupportingPieceData ((A₀).model g n X) t)
    (hs : IsPreconnected (carrier ((A₀).model g n X) s)) (ht : IsPreconnected (carrier
      ((A₀).model g n X) t))
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬ SimpleTrace ((A₀).model g n X) γ)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty)
    (Lambda : ℝ) (hLs : (∑ γ ∈ s, ((A₀).model g n X).curves.length γ) ≤ Lambda)
    (hLt : (∑ γ ∈ t, ((A₀).model g n X).curves.length γ) ≤ Lambda) :
    ∃ Y : PhysicalBoundedCarrier ((A₀).model g n X) ((AC₀).complete_domain g n X) SP (4 *
      Lambda) (4 * Lambda),
      ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∪
        (Pt.piece.point '' intrinsicInterior Pt.piece.model)) ⊆ Y.val.val ∧
      ∃ Pu : SupportingPieceData ((A₀).model g n X) (s ∪ t),
        Y.val.val = Pu.piece.point '' intrinsicInterior Pu.piece.model ∧
        IsConnected Y.val.val ∧ 0 < Pu.piece.model.negativeEuler ∧
        carrierType Pu.piece.model ∈ typeBox (4 * Lambda) ∧
        2 * Pu.piece.model.genus + Pu.piece.model.cusps + Pu.piece.model.boundaries ≤ eulerCap
          (4 * Lambda) + 2 :=
  actual_overlapping_supports_enter_counted_pool
    ((A₀).model g n X) ((AC₀).complete_domain g n X) (chosenWPLift W₀ g n hst X) SP
    s t Ps Pt hs ht hNon hOver Lambda hLs hLt

open Classical in
theorem joint_overlap_envelope
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 1 ≤ j)
    (ell U : ℝ) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (C : ℝ) (N0 : ℕ), 0 < C ∧ 3 ≤ N0 ∧ ∀ (g n : ℕ) (hstable : WP.Stable g n),
      N0 ≤ g → (n : ℝ) / (g : ℝ) ∈ Icc ell U → ∀ Ctest : ℝ, 0 ≤ Ctest →
      ∃ Z : (G₀).Moduli g n (fun _ => 0) → ℝ≥0∞, Measurable Z ∧
        (∀ SP : ∀ X : (G₀).Moduli g n (fun _ => 0), SupportingPieceClassics ((A₀).model g n X)
          ((AC₀).complete_domain g n X),
          ∀ F : (Fin j → PSL2) → (Fin j → PSL2) → ℝ≥0∞,
          Measurable (Function.uncurry F) → (∀ a b, F a b ≤ ENNReal.ofReal Ctest) →
          ∀ X : (G₀).Moduli g n (fun _ => 0),
            sourceOverlapIntegral ((A₀).model g n X) ((AC₀).complete_domain g n X)
              ((B₀).regularity g n hstable X)
              (SP X) R j F ≤ Z X) ∧
        (∫⁻ X, Z X ∂wpProbability (G₀) g n) ≤ ENNReal.ofReal (C * (g : ℝ) * Ctest) :=
  original_overlap_homogeneous_envelope_positive_compact
    A₀ T₀ (AC₀).complete_domain W₀ (markedBoundarySource J₀).slices
    WP.V5.Local.FrameHaar.fixedFrameHaarGeometry R hR j hj ell U hell hLU

open Classical in
theorem joint_overlap_window
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 1 ≤ j)
    (ell U : ℝ) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (C : ℝ) (N0 : ℕ), 0 < C ∧ 3 ≤ N0 ∧ ∀ (g n : ℕ) (hstable : WP.Stable g n),
      N0 ≤ g → (n : ℝ) / (g : ℝ) ∈ Icc ell U → ∀ Ctest : ℝ, 0 ≤ Ctest →
      ∃ Z : (G₀).Moduli g n (fun _ => 0) → ℝ≥0∞, Measurable Z ∧
        (∀ SP : ∀ X : (G₀).Moduli g n (fun _ => 0), SupportingPieceClassics ((A₀).model g n X)
          ((AC₀).complete_domain g n X),
          ∀ f : WindowTuple R j → ℝ, Measurable f → (∀ a, ‖f a‖ ≤ Ctest) →
          ∀ X : (G₀).Moduli g n (fun _ => 0),
            ((area ((B₀).group g n hstable X) univ) ^ 2)⁻¹ *
              sourceOverlapIntegral ((A₀).model g n X) ((AC₀).complete_domain g n X)
                ((B₀).regularity g n hstable X)
                (SP X) R j (fun a b => ENNReal.ofReal ‖extendWindowTest f a * extendWindowTest f
                  b‖) ≤ Z X) ∧
        (∫⁻ X, Z X ∂wpProbability (G₀) g n) ≤ ENNReal.ofReal (C * Ctest ^ 2 / (g : ℝ)) :=
  original_window_overlap_second_moment_envelope_positive_compact
    A₀ T₀ (AC₀).complete_domain W₀ (markedBoundarySource J₀).slices
    WP.V5.Local.FrameHaar.fixedFrameHaarGeometry R hR j hj ell U hell hLU

end WP.V5.NSSecond
