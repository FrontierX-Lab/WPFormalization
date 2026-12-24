import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineLaplacian


/-! The trace form is covariant under a moving holomorphic change of fibre coordinates. -/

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
local notation "J₄" => Hermitian.J d₄
local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model d₄} {z : ℂ} {a : B → ℂ} {f g : B → ℝ}
local notation "F" => leafMove a
local notation "D" => fderiv ℝ (leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : B → ℂ}

theorem leafMove_density (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z)))
    (u v : Model d₄) :
    traceWedge (deformation J₄ f u (x, z)) (deformation J₄ f v (x, z)) =
      |(fderiv ℝ (l) z).det| * traceWedge (deformation J₄ g u ((F) (x, z)))
        (deformation J₄ g v ((F) (x, z))) := by
  have hc := leafMove_square ha hf hg (leafMove_gauge ha hn hb h₁ h₂).1 u v
  have hr := leafMove_laplacian ha hn hb hf hg h₁ h₂ u v
  have hs := differential_identity J₄ hf u v x z (hyperbolic_chart hf (metric_of_chart h₁))
  have ht := differential_identity J₄ hg u v x ((l) z)
    (hyperbolic_chart hg (metric_of_chart h₂))
  dsimp only at hs ht
  change 2 * π ^ 2 * twoTwo (hessian K f) (hessian K f) (hor u) (hor v) A₄ B₄ (x, z) = _ at hs
  change 2 * π ^ 2 * twoTwo (hessian K g) (hessian K g) (hor u) (hor v) A₄ B₄
    ((F) (x, z)) = _ at ht
  rw [hc, mul_left_comm, ht, hr] at hs
  change traceWedge (deformation J₄ f u (x, z)) (deformation J₄ f v (x, z)) =
    |(fderiv ℝ (l) z).det| * traceWedge (deformation J₄ g u (x, (l) z))
      (deformation J₄ g v (x, (l) z))
  linear_combination -hs

theorem leafMove_trace (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (he : f =ᶠ[𝓝 (x, z)] poincareLog (b ∘ (F))) (u v : Model d₄) :
    traceWedge (deformation J₄ f u (x, z)) (deformation J₄ f v (x, z)) =
      |(fderiv ℝ (l) z).det| *
        traceWedge (deformation J₄ (poincareLog b) u ((F) (x, z)))
          (deformation J₄ (poincareLog b) v ((F) (x, z))) := by
  have hh : ∀ᶠ p in 𝓝 (x, z), RegularMap (b ∘ (F)) p := by
    have h : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
    filter_upwards [leafMove_near ha hn, h.continuousAt.eventually hb] with p hp hq
    exact (leafMove_regular hp.1 hp.2 hq).1
  obtain ⟨f₁, hf, h₁, eq₁⟩ := map_extension hh
  obtain ⟨g₁, hg, h₂, eq₂⟩ := map_extension hb
  have eh (w) : deformation J₄ f₁ w (x, z) = deformation J₄ f w (x, z) :=
    (beltrami_germ (eq₁.trans he.symm) Z₄ (basePair J₄ w)).self_of_nhds
  have ek (w) : deformation J₄ g₁ w ((F) (x, z)) =
      deformation J₄ (poincareLog b) w ((F) (x, z)) :=
    (beltrami_germ eq₂ Z₄ (basePair J₄ w)).self_of_nhds
  rw [← eh u, ← eh v, ← ek u, ← ek v]
  exact leafMove_density ha hn hb hf hg h₁ h₂ u v


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
