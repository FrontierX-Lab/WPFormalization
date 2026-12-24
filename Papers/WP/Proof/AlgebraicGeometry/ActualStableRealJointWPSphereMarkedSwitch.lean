import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedBase

/-! Changing the displacement while fixing all four marked points. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

theorem MarkedFlow.auxiliary (h : MarkedFlow.Control i flow) (w : ℂ) :
    ∃ ψ : ℂ → ℂ, HasCompactSupport ψ ∧ ContDiff ℝ 1 ψ ∧
      ψ =ᶠ[𝓝 (flow.affineDisk 0)] 0 ∧ ψ =ᶠ[𝓝 (flow.affineDisk w)] 0 ∧
      ∀ z, z ∉ range flow.affineBase → flow.φ z = ψ z := by
  let U := (range (marked h₄ (C := Y₀ x)))ᶜ
  let l := loc h₄ (Y₀ x) false
  have hu : IsOpen (l ⁻¹' U) :=
    (finite_range _).isClosed.isOpen_compl.preimage (loc_analytic h₄ _ false).continuous
  have hw : flow.affineDisk w ∈ l ⁻¹' U := by
    rintro ⟨j, hj⟩
    exact flow.affine_free w j hj.symm
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.mp hu _ hw
  let χ : ContDiffBump (flow.affineDisk w) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ := fun z => flow.φ z * (1 - (χ z : ℂ))
  have hs : HasCompactSupport ψ := h.1.mul_right
  have hc : ContDiff ℝ 1 ψ := h.2.1.mul
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp χ.contDiff))
  refine ⟨ψ, hs, hc, ?_, ?_, ?_⟩
  · filter_upwards [flow.germ] with z hz
    exact (congrArg (fun p : ℂ => p * (1 - (χ z : ℂ))) hz).trans (zero_mul _)
  · filter_upwards [closedBall_mem_nhds (flow.affineDisk w) χ.rIn_pos] with z hz
    simp only [ψ, χ.one_of_mem_closedBall hz, Complex.ofReal_one, sub_self, mul_zero,
      Pi.zero_apply]
  intro z hz
  have ht : χ.rOut ≤ dist z (flow.affineDisk w) := by
    by_contra! ht
    apply hz
    exact (flow.base_range z).mpr fun j hj => hd (mem_ball.mpr ht) ⟨j, hj.symm⟩
  simp only [ψ, χ.zero_of_le_dist ht, Complex.ofReal_zero, sub_zero, mul_one]

theorem MarkedFlow.switch (h : MarkedFlow.Control i flow) (w : ℂ) :
    ∃ (ψ : ℂ → ℂ) (j : ℂ → ℍ ≃ₜ ℍ), HasCompactSupport ψ ∧ ContDiff ℝ 1 ψ ∧
      ψ =ᶠ[𝓝 (flow.affineDisk 0)] 0 ∧ ψ =ᶠ[𝓝 (flow.affineDisk w)] 0 ∧
      (∀ u, ContinuousAt (fun v : ℂ × ℍ => j v.1 v.2) (0, u)) ∧
      (∀ u, j 0 u = u) ∧ (∀ t u, flow.φ (flow.affineBase u) = ψ (flow.affineBase u) →
        j t u = u) ∧
      ∀ᶠ y in 𝓝 x, ∀ u, flow.affineBase (j (flow.t y) u) +
        flow.t y * flow.φ (flow.affineBase (j (flow.t y) u)) =
        flow.affineBase u + flow.t y * ψ (flow.affineBase u) := by
  obtain ⟨ψ, hs, hc, ha, hw, hm⟩ := flow.auxiliary h w
  obtain ⟨j, hj, he, hf, ht⟩ := switch_bump flow.base_cover h.1 h.2.1 hs hc hm
  have h₀ : Tendsto flow.t (𝓝 x) (𝓝 0) := by
    simpa only [flow.vanishes] using flow.parameter.continuousAt.tendsto
  exact ⟨ψ, j, hs, hc, ha, hw, hj, he, hf, h₀.eventually ht⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
