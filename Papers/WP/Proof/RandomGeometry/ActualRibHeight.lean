import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOldDelaunayRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualRootDelaunay
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The actual finite WP dictionary fixes the physical rib height and its uniform tail. -/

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

namespace WP.V5.Brownian.BC.OpeningHead

open Set MeasureTheory Filter
open scoped UpperHalfPlane ENNReal MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry Common
open WP.V5.CuspOpening WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking

set_option maxHeartbeats 2400000 in
-- Instantiate all finite strict charts in the same actual source.
/-- The original root ribs have the uniform inverse-square tail,
including the triply punctured case on the same normalized atlas. -/
theorem joint_actual_rib_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ hs : WP.Stable 0 (N+2),
      let B := B₀
      let W := (W₀).typeData 0 (N+2) hs
      let F := actualFiniteWPNormalizedGeometrySource
      let D := actualFiniteWPDictionary W
      ∃ H_Q : (G₀).Moduli 0 (N+2) (fun _ => 0) → ℝ, Measurable H_Q ∧
        (∀ H : ℝ, 2 ≤ H →
          WP.External.wpProbability (G₀) 0 (N+2) {X | H < H_Q X} ≤ ENNReal.ofReal (C/H^2)) ∧
        (∀ᵐ X ∂WP.External.wpProbability (G₀) 0 (N+2),
          ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
            let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
            let R := F.realize t
            ∃ C : PSL2,
              (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj C).toMonoidHom =
                holonomyGroup R.geometry.atlas ∧
              C * (((W.sourceCusps X).peripheral.generator 0) : PSL2) * C⁻¹ =
                (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
              ∃ S : Set ℍ,
                (if N = 1 then S = oldOpeningTriplyPuncturedRibs t.val R else
                  ∃ v ∈ oldOpeningRootVoronoiCorner t R,
                    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re=v.re ∧ v.im≤z.im} ∧
                    S = oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v) ∧
                IsGreatest (UpperHalfPlane.im '' S) (H_Q X)) := by
  obtain ⟨C,hC,h⟩ :=
    original_wp_actual_root_rib_height_tail (A := A₀) (hc := (AC₀).complete_domain)
      actual_old_opening_root_delaunay
  refine ⟨C,hC,?_⟩
  intro N hN hs B W F D
  exact h N hN B hs W F D

end WP.V5.Brownian.BC.OpeningHead
