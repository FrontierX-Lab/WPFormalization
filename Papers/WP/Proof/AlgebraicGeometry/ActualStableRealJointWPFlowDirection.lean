import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowNull

/-! Differentiating a fibre coordinate in moving horizontal directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus
open Drop.Several
open scoped ComplexConjugate

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



variable (v : Model m)
local notation "Λ" f:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

theorem dz_leaf {u : B → ℂ} (ha : AnalyticAt ℂ a (x, z)) (hu : SmoothAt u ((F) (x, z))) :
    dz Z₄ (u ∘ (F)) (x, z) = deriv (l) z * dz Z₄ u ((F) (x, z)) := by
  have hb : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hc : D B₄ = K (D A₄) := by
    rw [show B₄ = K A₄ from (Prod.ext (map_zero J₄) (mul_one _)).symm,
      hb.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (F) (x, z)) Complex.I A₄
  have he : dz Z₄ (u ∘ (F)) (x, z) = dz (Liouville.pair K (D A₄)) u ((F) (x, z)) := by
    simp only [dz, Liouville.pair, rd, fderiv_comp (x, z) (hu.differentiableAt (by simp))
      (hb.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hc]
  rw [he, (Several.leafMove_differential ha).2, dz_ver]
  rfl

theorem directional_vertical (ha : AnalyticAt ℂ a (x, z)) (w : ℂ) :
    rd (v, w) a (x, z) = rd (hor v) a (x, z) + w * dz Z₄ a (x, z) := by
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  have he := vertical_hol (ha.contDiffAt.restrict_scalars ℝ) hl.differentiableAt
  rw [rd_pair_sum a J₄, ← rd_real_pair, he.1, mul_zero, add_zero]; rfl

theorem dz_apply (ha : AnalyticAt ℂ a (x, z)) :
    D (v, (Λ f) (x, z)) = (v, rd (v, (Λ f) (x, z)) a (x, z)) := by
  have hh := ((ContinuousLinearMap.fst ℝ (Model m) ℂ).hasFDerivAt).prodMk
    (ha.differentiableAt.restrictScalars ℝ).hasFDerivAt
  exact DFunLike.congr_fun hh.fderiv (v, (Λ f) (x, z))

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
