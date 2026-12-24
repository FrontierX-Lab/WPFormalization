import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreFiveValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiUpper

/-! Correct the disk coordinate by the actual cotangent frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "V₅" => Model (WP.dimension 0 5)
local notation "C₅" => StableMarkedCurveFamily G₀ 0 5
variable (C : C₅) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
local notation "M₅" x:max => Surface h₅ x
local notation "Ref" => CompleteSurface (Subtype.val (R₄))
local notation "SL₂" => SL(2, ℝ)

local notation "Γ" r:max => linearGroup (markedImage r)
local notation "Pr" r:max => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)
local notation "Target" r:max => CompleteSurface (markedImage r)
local notation "Y₄" x:max => Surface h₄ (R₀ x)

theorem disk_parameter {G : ℂ → ℂ} (ha : AnalyticAt ℂ G 0) (hn : deriv G 0 ≠ 0)
    (hz : G 0 = 0) (d : ℂ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 = (deriv G 0)⁻¹ * d ∧
      ∀ᶠ w in 𝓝 0, G (f w) = d * w := by
  let u := HasStrictDerivAt.localInverse G (deriv G 0) 0 ha.hasStrictDerivAt hn
  have hu : AnalyticAt ℂ u (G 0) := ha.analyticAt_localInverse hn
  have he : deriv u (G 0) = (deriv G 0)⁻¹ :=
    (ha.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv
  have hu₀ : u (G 0) = 0 := (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hg : ∀ᶠ w in 𝓝 (G 0), G (u w) = w := ha.hasStrictDerivAt.eventually_right_inverse hn
  let g : ℂ → ℂ := fun z => d * z
  have hd : AnalyticAt ℂ g 0 := analyticAt_const.mul analyticAt_id
  have hd' : deriv g 0 = d := ((hasDerivAt_id' (0 : ℂ)).const_mul d).deriv.trans (mul_one _)
  have h₀ : g 0 = G 0 := (mul_zero _).trans hz.symm
  rw [← h₀] at hu he hu₀ hg
  exact ⟨u ∘ g, hu.comp hd, hu₀, by rw [deriv_comp 0 hu.differentiableAt hd.differentiableAt,
    he, hd'], hd.continuousAt.eventually hg⟩

theorem upper_analytic (T : SL₂) : AnalyticAt ℂ (Beltrami.upper T) 0 ∧
    deriv (Beltrami.upper T) 0 ≠ 0 := by
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Beltrami.upper T) 0 :=
    (UpperHalfPlane.contMDiff_coe _).comp 0 (diskLift_analytic T (mem_ball_self one_pos))
  refine ⟨(contMDiffAt_iff_contDiffAt.mp ha).analyticAt, fun he => ?_⟩
  have h := upper_ratio T
  rw [he] at h
  norm_num at h

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
