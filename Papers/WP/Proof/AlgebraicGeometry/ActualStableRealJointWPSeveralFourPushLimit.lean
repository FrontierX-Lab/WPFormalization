import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafNativeKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspComplement

/-! Every base derivative of the clipped inner contribution tends to zero. -/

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

theorem fourth_kernel_control (μ : SourceMetric h₄)
    (j : Fin (qₙ + 3)) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) j)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∃ R > 0, ∀ r > 0, r ≤ R → ∀ χ : B → ℝ,
      (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
      let F := fun p : B => χ p * sliceKernel μ N₄ (D).i (L) (p.1, σ p.1 + p.2)
      ∃ m : ℂ → ℝ, IntegrableOn m (closedBall (0 : ℂ) r) ∧
        ∀ n, Envelope x r m n F := by
  obtain ⟨T, g, hT, hu, hc, hg, he'⟩ :=
    native_section_disk N₄ U₄ hx S k (fun _ _ _ => rfl) μ j σ ha hz he ho
  have hw := native_sheet_smooth hx S k μ σ ha hz
  have hk := native_shifted_kernel N₄ U₄ hx S k μ σ (fun _ _ _ => rfl) ha hz ho
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.and hk.eventually_nhds)
  obtain ⟨s, hs, hs', hi⟩ := joint_integrable hT (hc _ (mem_ball_self hT))
  refine ⟨min R s, lt_min hR hs, ?_⟩
  intro r hr hr' χ hχ F
  have hrs := hr'.trans (min_le_right _ _)
  have hrt := hrs.trans hs'
  have hrR := hr'.trans (min_le_left _ _)
  have hq (y : Model d₄) (hy : y ∈ ball x r) (z : ℂ)
      (hz' : z ∈ closedBall (0 : ℂ) r) : (y,z) ∈ closedBall (o) r := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_ball.mp hy).le (mem_closedBall.mp hz')
  obtain ⟨hu', hc'⟩ := closed_radii hrt hu hc
  let Y₀ := fun p : B => (p.1, σ p.1 + p.2)
  let W := fun p => readMetric μ (D).i (L) (Y₀ p) (ver _ 1) (ver _ Complex.I)
  have ht := front_control (W := W) hr hu' hc'
    (fun p hp => hg p (closedBall_subset_closedBall hrt hp))
    (fun y hy z hz' => he' _ (closedBall_subset_closedBall hrt (hq y hy z hz')))
    (fun _ hp => (h (closedBall_subset_closedBall hrR hp)).1) hχ
  refine ⟨_, hi.mono_set (closedBall_subset_closedBall hrs), ?_⟩
  intro n
  refine (ht n).congr ?_
  intro y hy z hz' hn
  have hp := (h (closedBall_subset_closedBall hrR (hq y hy z hz'))).2
  filter_upwards [hp, (continuous_snd.tendsto (y,z)).eventually
    (eventually_ne_nhds hn)] with p hp' hn'
  exact congrArg (χ p * ·) (hp' hn').symm

theorem fourth_push_limit (μ : SourceMetric h₄)
    (j : Fin (qₙ + 3)) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) j)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∃ R > 0, ∀ r > 0, r ≤ R → ∀ χ : B → ℝ,
      (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
      let F := fun p : B => χ p * sliceKernel μ N₄ (D).i (L) (p.1, σ p.1 + p.2)
      let T := fun n : ℕ => (1 - cut n) * F
      (∀ y ∈ ball x r, IntegrableOn (fun z => F (y, z)) (closedBall (0 : ℂ) r)) ∧
      ContDiffOn ℝ ∞ (diskPush r F) (ball x r) ∧
      (∀ n : ℕ, (∀ y ∈ ball x r, IntegrableOn (fun z => T n (y, z)) (closedBall (0 : ℂ) r)) ∧
        ContDiffOn ℝ ∞ (diskPush r (T n)) (ball x r)) ∧
      ∀ b c, Tendsto (fun n => hessian J₄ (diskPush r (T n)) b c x) atTop (𝓝 0) := by
  obtain ⟨R, hR, h⟩ := fourth_kernel_control hx S k μ j σ ha hz he ho
  refine ⟨R, hR, ?_⟩
  intro r hr hr' χ hχ F T
  obtain ⟨m, hi, hu⟩ := h r hr hr' χ hχ
  exact ⟨fun _ hy => (hu 0).integrable hi hy, disk_smooth hu hi,
    fun n => ⟨fun _ hy => (complementary_bound hu n 0).integrable hi hy,
      disk_smooth (complementary_bound hu n) hi⟩,
    complementary_hessian J₄ hu hi (mem_ball_self hr)⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
