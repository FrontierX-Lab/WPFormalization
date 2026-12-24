import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPJointK11Rate
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPhysicalStarK11

/-! K.11 with physical, labelled Campbell disintegration and the actual fixed-twist event. -/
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

open Filter
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers

local notation "JO" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => WeilPeterssonGeometry.toIntersectionRealization (JO)
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I₀ h₀
local notation "J₀" => actualCanonicalWPCuts I₀ h₀

set_option maxHeartbeats 2200000 in
-- No supplied chart, Campbell formula or orbit law occurs among the inputs.
theorem actual_joint_physical_K11 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (D : ClassicalBorderedSlices (W₀)), 0 < C ∧
      (∀ g n (st : Stable g n) L hL,
        (D.typeSource g n st).family.measure L hL = actualWPStableMeasure g n st L hL ∧
        (D.typeSource g n st).toOriginal L hL = (actualWPStableModuliEquiv g n L st hL).symm) ∧
      (∀ n : ℕ → ℕ,
        (∀ᶠ g in atTop, 2 * k ≤ n g ∧ ((n g - k : ℕ) : ℝ) ≤ Real.sqrt g) →
        ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2 * k ≤ n g)
          (o : PantsStarOrbit (T₀) g (n g) k),
          PhysicalStarK11 I₀ h₀ o hg D hn C) ∧
      ∀ S R width : ℕ → ℝ,
        (∀ᶠ g in atTop, 0 ≤ S g ∧ 0 ≤ R g ∧ 0 ≤ width g) →
        Tendsto (fun g => S g / Real.log (g : ℝ)) atTop (𝓝 0) →
        Tendsto (fun g => R g / Real.log (g : ℝ)) atTop (𝓝 0) →
        Tendsto (fun g => width g / Real.log (g : ℝ)) atTop (𝓝 0) →
        Tendsto (fun g : ℕ => ENNReal.ofReal (let R' := R g + width g + 1
          C * Real.exp (C * (S g + R' + 1)) * (1 + S g + R')^C *
            (g : ℝ)^(-1/2 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C,D,hC,hD,h,hLim⟩ := actual_joint_K11_bound_and_limit k hk
  refine ⟨C,D,hC,hD,?_,hLim⟩
  intro n hn
  filter_upwards [h n hn] with g hg
  intro hg' hkg o
  apply physical_star_K11_of_bound I₀ h₀ o hg' D hk hkg C
  intro s S R hS hR hs
  refine ⟨actualRejectedComplement D o hg' hkg s S R,?_,hg hg' hkg o s S R hS hR hs⟩
  intro y p hp l hx hbad
  exact ⟨p,hp,l,hx,hbad⟩

end WP.V5.Stage1.LiteralCutTransplant
