import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreDiskParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreUniversalValue

/-! Read the genuine smooth fibre weight from its moving centered disk. -/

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
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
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
local notation "R₄" => actualWPReference 0 (qₙ + 3) h₄
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
local notation "M₅" x:max => Surface h₅ x
local notation "Ref" => CompleteSurface (Subtype.val (R₄))
local notation "SL₂" => SL(2, ℝ)

local notation "Γ" r:max => linearGroup (markedImage r)
local notation "Pr" r:max => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)
local notation "Target" r:max => CompleteSurface (markedImage r)
local notation "Y₄" x:max => Surface h₄ (R₀ x)

open WP.Geometry.SectionConormal

theorem disk_weight (r : unit G₀ ≅ markedCotangent C 0) {G Q : ℂ → ℂ}
    (hg : AnalyticAt ℂ G 0) (hg' : deriv G 0 ≠ 0) (hg₀ : G 0 = 0)
    (hq : AnalyticAt ℂ Q 0) (hq' : deriv Q 0 ≠ 0) (hq₀ : Q 0 = 0)
    (h : DiskReading C G Q) :
    cotangentWeight h₄ (genusZero_uniformizes h₄) r =
      1 / (4 * (‖deriv Q 0‖ ^ 2 * ((‖deriv G 0‖ ^ 2)⁻¹ * ‖normalizedScale C r‖ ^ 2))) := by
  obtain ⟨T, ρ, e, hm, he⟩ := h
  obtain ⟨A, x, t, ht₀, ht, hd, hA⟩ := normalizedScale_spec C r
  obtain ⟨f, hf, hf₀, hf', hu⟩ := disk_parameter hg hg' hg₀ (normalizedScale C r)
  let a := Q ∘ f
  have h₀ : a 0 = 0 := (congrArg Q hf₀).trans hq₀
  have h₁ : AnalyticAt ℂ Q (f 0) := hf₀.symm ▸ hq
  have ha : AnalyticAt ℂ a 0 := h₁.comp hf
  have h₂ : deriv a 0 = deriv Q 0 * ((deriv G 0)⁻¹ * normalizedScale C r) := by
    unfold a
    rw [deriv_comp 0 h₁.differentiableAt hf.differentiableAt, hf₀, hf']
  have hn : deriv a 0 ≠ 0 :=
    h₂.trans_ne (mul_ne_zero hq' (mul_ne_zero (inv_ne_zero hg') (normalizedScale_ne C r)))
  have hb : MarkedBranch h₄ (F := C) ρ e r (Beltrami.upper T ∘ a) := by
    obtain ⟨hk, hk'⟩ := upper_analytic T
    rw [← h₀] at hk
    refine ⟨hk.comp ha, ?_, A, x, t, ht₀, ht, hd, ?_⟩
    · rw [deriv_comp 0 hk.differentiableAt ha.differentiableAt, h₀]
      exact mul_ne_zero hk' hn
    have hL := hf.continuousAt.tendsto
    rw [hf₀] at hL
    filter_upwards [hL.eventually he, hu, hA] with w hw hfw hw'
    refine ⟨diskLift T (Q (f w)), rfl, ?_⟩
    rw [← forget_param C, hw', ← hfw]
    exact hw
  rw [marked_weight h₄ (F := C) (genusZero_uniformizes h₄) ρ e r hm hb
    (upper_branch T h₀ hn).1, Real.exp_log (by have := norm_pos_iff.mpr hn; positivity)]
  rw [h₂, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow]
  ring

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
