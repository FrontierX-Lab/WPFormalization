import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalGap
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionUnit

/-! The two-point separation on the actual old curve differs from the divisor by a unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Drop.Genus

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₀" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
local notation "R₀" => complexify (WP.dimension g (n + 1))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "A" => Pieces.curve P₀ idx
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀ idx)) y
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {x : Model (WP.dimension g (n + 1))}
variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}


set_option maxHeartbeats 650000 in
-- Use both vertical derivatives to certify nonvanishing of the quotient.
theorem spin_gap_unit (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t) :
    ∃ u : V → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, spinGap hr i t c y = (F).density i t y * u y := by
  obtain ⟨v,_,hv⟩ := spin_gap_vertical_all hr i hx t hz hc ht
  obtain ⟨Y,_,hY⟩ := spin_frame_all hr i hx t hz
  have hn := hY.self_of_nhds.2.1
  have hr₀ : (F).density i t x = 0 := by
    change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz
  refine Division.unit (spin_gap_analytic hr i hx t hz hc ht).1
    ((F).analytic_density i t x hx) hr₀ ?_ ?_ ?_
  · intro h
    rw [h] at hn
    exact zero_ne_one hn
  · intro h
    exact hv (by rw [h]; rfl)
  filter_upwards [(Q i).coordinates.isOpen.eventually_mem hx] with y hy h
  have hz' : (sectionAt hr t).coord i ((R₀).symm y) = 0 := by
    change (F).density i t ((R₀) ((R₀).symm y)) = 0
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  rw [spinGap,spinPosition,landing_mark hr i hy t hz',spinRetained,sub_self]


end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
