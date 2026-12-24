import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiscControl

/-! At zero lengths no individual marked cotangent metric is needed.
The geometric input consists of scalar chart readings with the determinant jump,
marked length and twist data, and local oscillation bounds. -/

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

open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem moderate_reading {f : Idx → V → ℝ} {N : Scalar hr 0}
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, N.Positive i y)
    (hw : ∀ i, ∀ y ∈ smoothOpen hr i, N.value i y = f i y)
    {i : Index (families hr)} {p : V} (hd : AxisDiscs hr i p (f i)) :
    N.metrics.Moderate 0 i p := by
  apply N.moderate i p
  apply controlled_discs (hp i)
  intro E
  obtain ⟨B, hB, he⟩ := hd E
  refine ⟨B, hB, ?_⟩
  filter_upwards [he] with z hz hu k
  exact disc_congr (((smooth_open hr i).eventually_mem hu).mono
    (fun a ha => (hw i a ha).symm)) (hz hu k)

def CuffInput (hr : 2 < 2 * g + n) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let L : Fin n → ℝ := 0
  let C := actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L (fun _ => le_rfl)
  ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass P L)
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C)
    (f : Index (families hr) → V → ℝ),
    InvariantDifference hr L f ∧ RatioAtlas hr (sectionFN F hσ) J f ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → AxisDiscs hr i p (f i)

theorem cuff_class_of_readings (hc : CuffInput hr) :
    CuffClass hr ((2 * Real.pi ^ 2) • logarithmic hr) := by
  obtain ⟨σ, hσ, J, f, hf, ha, hb⟩ := hc
  let F := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  obtain ⟨N, _, hp, hw⟩ := ratio_potentials (sectionFN F hσ) ha hf
  let U := N.metrics.connections.potential 0
  refine ⟨σ, hσ, J, fun i => extDeriv (U.form i), ?_, N.metrics.represents_current ?_⟩
  · exact represents_cuffs _ ha hw
  exact fun i p hy hn => moderate_reading hp hw (hb i p hy hn)

end Periods
end Goldman
end Holonomy
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
