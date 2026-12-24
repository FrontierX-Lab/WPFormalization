import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTruncate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCalibratedLevi

/-! At zero boundary lengths the cuff two-form and its compact representatives.
The analytic input is a calibrated ratio atlas, without any volume comparison. -/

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

/-- The signed sum of the actual length and twist differentials, before passage
to any class on the compactification. -/
def cuffPairing (m : V → X₀) (x v w : V) : ℝ :=
  ∑ j, (fderiv ℝ (cuff D j ∘ m) x v * angleVelocity F m x w j -
    fderiv ℝ (cuff D j ∘ m) x w * angleVelocity F m x v j)

theorem cuff_potential {i : Idx} {x : V} (hx : x ∈ smoothOpen hr i)
    {m : V → X₀} {f : V → ℝ} (h : RatioReadout F f m x)
    {N : Scalar hr L} (he : N.value i =ᶠ[𝓝 x] f) (v w : V) :
    extDeriv ((N.metrics.connections.potential L).form i) x ![v, w] =
      cuffPairing F m x v w := by
  rw [N.metrics.connections.derivative L i hx]
  exact (N.curvature_apply i hx v w).trans (calibrated_levi F hx h he v w)

def RepresentsCuffs (J : Identification g C) (U : Physical.Potential hr L) : Prop :=
  ∀ i, ∀ x ∈ smoothOpen hr i, ∃ m : V → X₀, ContinuousAt m x ∧
    (∀ᶠ z in 𝓝 x, ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
      forgetMarking P L (m z)) ∧
    ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 x, ∀ v w : V,
      extDeriv (U.form i) z ![v, w] = cuffPairing F (BorderedWP.move P L C b ∘ m) z v w

theorem represents_cuffs {J : Identification g C} {f : Idx → V → ℝ}
    (ha : RatioAtlas hr F J f) {N : Scalar hr L}
    (he : ∀ i, ∀ y ∈ smoothOpen hr i, N.value i y = f i y) :
    RepresentsCuffs F J (N.metrics.connections.potential L) := by
  intro i x hx
  obtain ⟨m, hm, hb⟩ := ha i x hx
  refine ⟨m, ratio_continuous F (ratio_identity F hb), hm, fun b => ?_⟩
  filter_upwards [hb b, (smooth_open hr i).eventually_mem hx] with z hz hs
  exact cuff_potential F hs hz (((smooth_open hr i).eventually_mem hs).mono (he i))

end Periods
end Goldman
end Holonomy
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
