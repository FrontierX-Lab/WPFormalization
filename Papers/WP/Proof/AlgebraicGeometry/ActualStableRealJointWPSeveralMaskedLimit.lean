import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceMaskedDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNativeSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourPushLimit

/-! The actual marked genus-zero clipped push converges at the level of base Hessians. -/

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
namespace Drop.Several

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
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)


open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "cut" n:max => (fun p : B => annulus ((n : ℝ) + 1) (Prod.snd p))

local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "wgt" => Relative.Cover.weight (χ₄) k k
local notation "dK" m:max => sliceKernel m N₄ (Patch.i (D)) (L)

theorem fourth_patch_integral (μ : SourceMetric h₄) :
    Slice.SmoothIntegral x (wgt * dK μ) := by
  obtain ⟨y, rfl⟩ := (complexify d₄).surjective x
  have hy : y ∈ smoothOpen h₄ i := ⟨hx, inferInstance⟩
  exact native_patch_smooth μ N₄ U₄ hy S (fun _ _ _ => rfl) k

theorem fourth_mask_limit (μ : SourceMetric h₄)
    (j : Fin (qₙ + 3)) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) j)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) (b c : Model d₄) :
    Tendsto (fun n : ℕ => hessian J₄ (push (Slice.mask σ n * (wgt * dK μ))) b c x)
      atTop (𝓝 (hessian J₄ (push (wgt * dK μ)) b c x)) := by
  have hw : ContDiff ℝ ∞ (wgt) :=
    (S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)).smooth k k
  have hk : HasCompactSupport (wgt) :=
    (S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)).compact k k
  obtain ⟨R, hR, h⟩ := fourth_push_limit hx S k μ j σ ha hz he ho
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp ha.eventually_analyticAt
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  let χ := (wgt) ∘ Slice.shift σ
  have hχ (p : B) (hp : p ∈ closedBall (o) r) : ContDiffAt ℝ ∞ χ p := by
    rw [mem_closedBall, Prod.dist_eq] at hp
    have hm := hs' (closedBall_subset_closedBall (min_le_left s R)
      (mem_closedBall.mpr (le_of_max_le_left hp)))
    have h₁ : ContDiffAt ℝ ∞ σ p.1 := hm.contDiffAt.restrict_scalars ℝ
    have h₂ : ContDiffAt ℝ ∞ (Slice.shift σ) p :=
      contDiffAt_fst.prodMk ((h₁.comp p contDiffAt_fst).add contDiffAt_snd)
    exact hw.contDiffAt.comp p h₂
  obtain ⟨_, _, ht, hh⟩ := h r hr (min_le_right s R) χ hχ
  exact Slice.masked_hessian_limit J₄ (HasCompactSupport.mul_right hk) ha.continuousAt
    hz hr (fourth_patch_integral hx S k μ) ht b c (hh b c)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
