import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffPairing

/-! The comparison uses the cuff pairing itself on smooth curves, with no determinant
or gauge condition in the definition of the class being tested. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)

variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
namespace Holonomy
local notation "X₀" => BorderedWP.MarkedClass P L

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise

open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP

variable {hr}


def CuffPullback (J : Identification g C) (α : Idx → V → Alt d₀ 2) : Prop :=
  ∀ i, ∀ x ∈ smoothOpen hr i, ∃ m : V → X₀, ContinuousAt m x ∧
    (∀ᶠ z in 𝓝 x, ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
      forgetMarking P L (m z)) ∧
    ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 x, ∀ v w : V,
      α i z ![v, w] = cuffPairing F (BorderedWP.move P L C b ∘ m) z v w

open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

/-- A compact class of the actual marked cuff pairing at zero boundary lengths. -/
def CuffClass (hr : 2 < 2 * g + n) (c : DegreeTwo hr) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let L : Fin n → ℝ := 0
  let C := actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L (fun _ => le_rfl)
  ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass P L)
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C)
    (α : Index (families hr) → V → Alt d₀ 2),
    CuffPullback (hr := hr) (sectionFN F hσ) J α ∧ RepresentsCurrent hr c α

theorem cuff_class_of_calibrated (hc : CalibratedComparison hr 0 (fun _ => le_rfl)) :
    CuffClass hr ((2 * Real.pi ^ 2) • logarithmic hr) := by
  obtain ⟨σ, hσ, J, f, r, hf, hr', ha, hb⟩ := hc
  let F := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  obtain ⟨N, _, hp, hw⟩ := ratio_potentials (sectionFN F hσ) ha (invariant_size hf hr')
  let U := N.metrics.connections.potential 0
  refine ⟨σ, hσ, J, fun i => extDeriv (U.form i), ?_, N.metrics.represents_current ?_⟩
  · exact represents_cuffs _ ha hw
  intro i p hy hn
  exact N.moderate i p (controlled_ratios (hp i) (hw i) (hb i p hy hn))

end Periods
end Goldman
end Holonomy
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
