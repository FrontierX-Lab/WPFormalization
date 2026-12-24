import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedReads


/-! The top relative curvature scales by the Jacobian of a holomorphic fibre map. -/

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

theorem leafMove_differential (ha : AnalyticAt ℂ a (x, z)) :
    (∀ v, ((D) v).1 = v.1) ∧
    ∀ w, (D) (ver (Model d₄) w) = ver (Model d₄) (fderiv ℂ (l) z w) := by
  have hf : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hd := (hf.differentiableAt.restrictScalars ℝ).hasFDerivAt
  constructor
  · intro v
    let L := ContinuousLinearMap.fst ℝ (Model d₄) ℂ
    have hh := L.hasFDerivAt.comp (x, z) hd
    rw [show ⇑L ∘ (F) = ⇑L from rfl] at hh
    exact congrArg (fun M : B →L[ℝ] Model d₄ => M v) (hh.unique L.hasFDerivAt)
  intro w
  let u (t : ℂ) := (x, t)
  let L := ContinuousLinearMap.inr ℝ (Model d₄) ℂ
  have hu (t : ℂ) : HasFDerivAt u L t := by
    simpa [u, L, ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  have hs := hd.comp (f := u) z (hu z)
  have hr := (hu ((l) z)).comp z (hl.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  exact congrArg (fun M : ℂ →L[ℝ] B => M w) (hs.unique hr)

theorem leafMove_square (ha : AnalyticAt ℂ a (x, z))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : Gauge K f g (F) (x, z)) (u v : Model d₄) :
    twoTwo (hessian K f) (hessian K f) (hor u) (hor v) A₄ B₄ (x, z) =
      |(fderiv ℝ (l) z).det| * twoTwo (hessian K g) (hessian K g)
        (hor u) (hor v) A₄ B₄ ((F) (x, z)) := by
  have hb : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  have hd : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (F) p :=
    hb.eventually_analyticAt.mono fun _ hp => hp.contDiffAt.restrict_scalars ℝ
  have hc : ∀ᶠ p in 𝓝 (x, z), ∀ w, fderiv ℝ (F) p (K w) = K (fderiv ℝ (F) p w) := by
    filter_upwards [hb.eventually_analyticAt] with p hp w
    rw [hp.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (F) p) Complex.I w
  let W := extDeriv (dc K g)
  have hp (s t : B) :
      hessian K f s t (x, z) = coefficients W ((D) s) ((D) t) ((F) (x, z)) := by
    rw [gauge_pull he hf hg hd hc, show coefficients W = _ from read_hessian K hg]
  have hu : twoTwo (hessian K f) (hessian K f) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (coefficients W) (coefficients W)
        ((D) (hor u)) ((D) (hor v)) ((D) A₄) ((D) B₄) ((F) (x, z)) := by
    simp only [twoTwo, hp]
  obtain ⟨ht, hn⟩ := leafMove_differential ha
  rw [hu, ← show coefficients W = _ from read_hessian K hg, read_wedge, read_wedge,
    hl.differentiableAt.fderiv_restrictScalars ℝ, hn, hn]
  have hv := volume_change (actualRealContinuousWedge 2 2 (W ((F) (x, z)))
    (W ((F) (x, z)))).toAlternatingMap ((D) (hor u)) ((D) (hor v)) (fderiv ℂ (l) z)
  rw [ht, ht] at hv
  exact hv

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
