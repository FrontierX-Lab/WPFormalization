import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedSheet


/-! Poincaré density along the actual holomorphic change of the fibre coordinate. -/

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
namespace Drop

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
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog fourMetric hx S k
local notation "w₄" => leafWeight fourMetric hx S k


open Physical.Holonomy.Goldman.Periods.Filling
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

def leafMove (b : B → ℂ) (p : B) : B := (p.1, b p)

theorem leafMove_regular {p : B} {b g : B → ℂ} (hb : AnalyticAt ℂ b p)
    (hn : deriv (fibreMap b p) p.2 ≠ 0) (hg : RegularMap g (leafMove b p)) :
    RegularMap (g ∘ leafMove b) p ∧ poincareLog (g ∘ leafMove b) p =
      poincareLog g (leafMove b p) + Real.log (Complex.normSq (deriv (fibreMap b p) p.2)) := by
  have hd : AnalyticAt ℂ (fibreMap b p) p.2 := hb.comp (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (leafMove b) p := analyticAt_fst.prod hb
  have he : fibreMap (g ∘ leafMove b) p = fibreMap g (leafMove b p) ∘ fibreMap b p := rfl
  have hr : RegularMap (g ∘ leafMove b) p := by
    refine ⟨hg.1.comp p (hh.contDiffAt.restrict_scalars ℝ), hg.2.1,
      ?_, ?_⟩
    · rw [he]
      exact hg.2.2.1.comp (f := fibreMap b p) p.2 hd.differentiableAt
    rw [he, deriv_comp p.2 (h := fibreMap b p) hg.2.2.1 hd.differentiableAt]
    exact mul_ne_zero hg.2.2.2 hn
  refine ⟨hr, ?_⟩
  rw [← Reflection.fibreLog_regular hr, ← Reflection.fibreLog_regular hg,
    Reflection.fibreLog, Reflection.fibreLog, branchLog, branchLog, he,
    deriv_comp p.2 (h := fibreMap b p) hg.2.2.1 hd.differentiableAt, Complex.normSq_mul]
  have hm : 0 < (fibreMap g (leafMove b p) (leafMove b p).2).im := hg.2.1
  have hv := Complex.normSq_pos.mpr hg.2.2.2
  have hv' : 2 * (fibreMap g (leafMove b p) (leafMove b p).2).im ^ 2 ≠ 0 := by positivity
  rw [← Real.log_mul (div_ne_zero hv.ne' hv') (Complex.normSq_pos.mpr hn).ne',
    div_mul_eq_mul_div]
  rfl

theorem leafMove_near {p : B} {b : B → ℂ} (hb : AnalyticAt ℂ b p)
    (hn : deriv (fibreMap b p) p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, AnalyticAt ℂ b q ∧ deriv (fibreMap b q) q.2 ≠ 0 := by
  let a := fun q : B => fderiv ℂ b q (0, 1)
  have ha : AnalyticAt ℂ a p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : B)).analyticAt _).comp hb.fderiv
  have he (q : B) (hq : AnalyticAt ℂ b q) : deriv (fibreMap b q) q.2 = a q := by
    have hh : HasDerivAt (fun w => (q.1, w)) ((0, 1) : B) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hh).deriv
  rw [he p hb] at hn
  filter_upwards [hb.eventually_analyticAt, ha.continuousAt.eventually_ne hn] with q hq hh
  exact ⟨hq, (he q hq).trans_ne hh⟩


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
