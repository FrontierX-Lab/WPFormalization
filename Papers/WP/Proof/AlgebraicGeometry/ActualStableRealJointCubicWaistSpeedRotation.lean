import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedChange

/-! Quadratic remainder for the genuine angular vector of the collision section. -/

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
-- Use the same old chart for the vertical derivative and for the divisor unit.
theorem spin_gap_rotation (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t)
    {Y : V → V} (hY : AnalyticAt ℂ Y x)
    (hd : ∀ᶠ y in 𝓝 x, fderiv ℂ (m₀) y (Y y) = 0 ∧
      fderiv ℂ ((F).density i t) y (Y y) = 1) :
    ∃ L : V → ℂ, AnalyticAt ℂ L x ∧ ∀ᶠ y in 𝓝 x,
      (fderiv ℂ (c ∘ (p₀)) y (spinVector hr i t Y y)).2 =
        spinRate (spinGap hr i t c y) + spinGap hr i t c y ^ 2 * L y := by
  obtain ⟨u,hu,hu₀,he⟩ := spin_gap_unit hr i hx t hz hc ht
  obtain ⟨L,hL,hb⟩ := spin_rate_change ((F).analytic_density i t x hx)
    hu hu₀ he hY (hd.mono fun _ h => h.2)
  refine ⟨L,hL,?_⟩
  filter_upwards [hd,hb,spin_gap_deriv hr i hx t hz hc ht] with y hy h₁ h₂
  exact (h₂ _ (spin_vertical hr i t hy.1 hy.2).1).symm.trans h₁

set_option maxHeartbeats 650000 in
-- Take a single bound in a neighborhood, including the collision locus itself.
theorem spin_gap_bound (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t)
    {Y : V → V} (hY : AnalyticAt ℂ Y x)
    (hd : ∀ᶠ y in 𝓝 x, fderiv ℂ (m₀) y (Y y) = 0 ∧
      fderiv ℂ ((F).density i t) y (Y y) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖(fderiv ℂ (c ∘ (p₀)) y (spinVector hr i t Y y)).2 - spinRate (spinGap hr i t c y)‖ ≤
        C * ‖spinGap hr i t c y‖ ^ 2 := by
  obtain ⟨L,hL,hb⟩ := spin_gap_rotation hr i hx t hz hc ht hY hd
  refine ⟨‖L x‖ + 1,by positivity,?_⟩
  have he : ∀ᶠ y in 𝓝 x, ‖L y‖ < ‖L x‖ + 1 :=
    hL.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hb,he] with y h h'
  rw [h,add_sub_cancel_left,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right h'.le (sq_nonneg _)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
