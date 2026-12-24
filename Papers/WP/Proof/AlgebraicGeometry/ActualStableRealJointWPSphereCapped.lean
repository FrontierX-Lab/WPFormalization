import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourTraceCaps

/-! The measured coefficient on the original chart as the four-ended relative pairing. -/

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
variable (i : Index (families h₄))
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

theorem intrinsic_coefficient (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ (f : V → Raw) (_ : SmoothTraces f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Y₀ z).prestable.projection, UniformizedBy h₄ (Y₀ z) (f z)) ∧
      intrinsic i x ![e₄, r₄] = fnJacobian (intrinsicFN (F₄)) (toMarkedClass ∘ f) x := by
  obtain ⟨f, hu, ht⟩ := marked_traces i x hx
  have h := coordinates_of_trace_lifts (F₄) (v := f) ht
  refine ⟨f, traces_of_lifts ht, hu, intrinsic_apply i x hx (q := toMarkedClass ∘ f) ?_ _ _⟩
  filter_upwards [h.eventually (by simp), hu] with z hz hz'
  obtain ⟨hs, he⟩ := hz'
  exact ⟨(single_represented_iff (F₄) (by decide)).mpr hz, hs,
    UniformizedBy.unique h₄ _ (f z) (genusZero_uniformizes h₄ (Y₀ z)).choose_spec he⟩

theorem intrinsic_capped (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ (f : V → Raw) (h : SmoothTraces f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Y₀ z).prestable.projection, UniformizedBy h₄ (Y₀ z) (f z)) ∧
      let ρ := ((leftProbe (F₄) (0 : Fin 1)).normalizedRep ∘ (toMarkedClass ∘ f)) x
      let U := velocity (regular_four_traces (F₄) h) e₄
      let W := velocity (regular_four_traces (F₄) h) r₄
      ∃ (R : Cut (D₄) (0 : Fin 1)), (ends R).length = 4 ∧
        (∀ b ∈ ends R, Peripheral (P₄) b) ∧
        ∀ (X Z : Mat), ∃ I K,
          Caps ρ (Periods.shifted ρ U X) R (segment (Periods.shifted ρ U X)) I ∧
          Caps ρ (Periods.shifted ρ W Z) R (segment (Periods.shifted ρ W Z)) K ∧
          intrinsic i x ![e₄, r₄] =
            capped R (simplex ρ (Periods.shifted ρ U X)) (simplex ρ (Periods.shifted ρ W Z))
              I K := by
  obtain ⟨f, h, hu, he⟩ := intrinsic_coefficient i x hx
  refine ⟨f, h, hu, ?_⟩
  rw [he]
  exact four_trace_caps (F₄) h

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
