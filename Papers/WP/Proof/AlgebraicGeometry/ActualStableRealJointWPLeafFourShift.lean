import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourDifferential


/-! Horizontal curvature for holomorphic translations which fix the central fibre. -/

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


open Relative

variable (σ : Model d₄ → ℂ)

def fourth_shift (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) : Relative.Change J₄ x where
  coord := OpenPartialHomeomorph.refl ℂ
  F p := (p.1, σ p.1 + p.2)
  fst _ := rfl
  fibre z _ := Prod.ext rfl (show σ x + z = z by rw [h₀, zero_add])
  hol _ _ := differentiableAt_id
  smooth z _ := by
    have h : AnalyticAt ℂ (fun p : B => (p.1, σ p.1 + p.2)) (x, z) :=
      analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
    exact h.eventually_analyticAt.mono fun _ he => he.contDiffAt.restrict_scalars ℝ
  linear z _ := by
    have h : AnalyticAt ℂ (fun p : B => (p.1, σ p.1 + p.2)) (x, z) :=
      analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
    filter_upwards [h.eventually_analyticAt] with p hp v
    rw [hp.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (fun t : B => (t.1, σ t.1 + t.2)) p) Complex.I v

theorem shifted_square (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {a b : B → ℝ}
    (hf : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ b)
    (he : a =ᶠ[𝓝 (x, z)] b ∘ (fourth_shift σ ha h₀).F) (u v : Model d₄) :
    twoTwo (hessian K a) (hessian K a) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K b) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fourth_shift σ ha h₀
  have hz : z ∈ T.coord.source := Set.mem_univ _
  have h (r s : B) : coefficients (extDeriv (dc K a)) r s (x, z) =
      coefficients (extDeriv (dc K b)) (fderiv ℝ T.F (x, z) r)
        (fderiv ℝ T.F (x, z) s) (T.F (x, z)) := by
    rw [read_hessian K hf, read_hessian K hg]
    exact Relative.pull he hf hg (T.smooth z hz) (T.linear z hz) r s
  have hh := T.wedge_change hz hf hg he h u v
  have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
  rw [show ⇑T.coord = id from rfl, fderiv_id, hdet, abs_one, one_mul,
    Relative.wedge, Relative.wedge, read_hessian K hf, read_hessian K hg] at hh
  exact hh

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
