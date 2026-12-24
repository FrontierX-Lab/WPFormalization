import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspWedgeConvergence

/-! Vanishing of the genuine two-term cutoff error on the marked genus-zero family. -/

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

theorem fourth_error (μ : SourceMetric h₄)
    (j : Fin (qₙ + 3)) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) j)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) (b c : Model d₄) :
    let v := fun p : B => leafWeight N₄ hx S k (p.1, σ p.1 + p.2)
    let t := centredRatio N₄ hx S k σ μ
    let w := fun p : B => logMetric μ (D).i ((L) (p.1, σ p.1 + p.2))
    let W := fun (g h : B → ℝ) (z : ℂ) =>
      twoTwo (hessian K g) (hessian K h) (hor b) (hor c) A₄ B₄ (x, z)
    let F := fun (n : ℕ) z => (W (cut n * t) w z + W (cut n * t) v z) -
      (cut n) (x, z) * (W t w z + W t v z)
    ∃ R > 0, ∀ r > 0, r ≤ R →
      (∀ n : ℕ, IntegrableOn (F n) (closedBall (0 : ℂ) r)) ∧
      Tendsto (fun n : ℕ => ∫ z in closedBall (0 : ℂ) r, F n z) atTop (𝓝 0) := by
  intro v t w W F
  let T := fun p : B => (p.1, σ p.1 + p.2)
  have ht : AnalyticAt ℂ T (o) := analyticAt_fst.prod ((ha.comp analyticAt_fst).add
    analyticAt_snd)
  have ht' : Tendsto T (𝓝 (o)) (𝓝 (o)) := by
    have h := ht.continuousAt.tendsto
    rwa [show T (o) = (o) from Prod.ext rfl (by change σ x + 0 = 0; rw [hz, add_zero])] at h
  have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
  obtain ⟨hl, hp⟩ := (D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) h₀
  have hw : ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ w p := by
    filter_upwards [ht.eventually_analyticAt, ht'.eventually hl.eventually_analyticAt,
      ht'.eventually hp] with p hs hs' hi
    change ContDiffAt ℝ ∞ (logMetric μ (D).i ∘ (L) ∘ T) p
    exact (log_smooth μ hi.1).comp p ((hs'.comp hs).contDiffAt.restrict_scalars ℝ)
  have hs : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 → ContDiffAt ℝ ∞ t p ∧ ContDiffAt ℝ ∞ v p := by
    obtain ⟨r, g, hr, hu, _, hg, h⟩ :=
      native_section_disk N₄ U₄ hx S k (fun _ _ _ => rfl) μ j σ ha hz he ho
    have hv : v = t + w := by
      funext p
      simp only [Pi.add_apply, v, t, w, centredRatio, sub_add_cancel]
    filter_upwards [closedBall_mem_nhds (o) hr, hw] with p hq hw' hn
    have hc := mem_closedBall.mp hq
    rw [Prod.dist_eq, max_le_iff] at hc
    have hf := (hu _ (mem_closedBall.mpr hc.1) _ (mem_closedBall.mpr hc.2) hn).self_of_nhds
    have hm : ContDiffAt ℝ ∞ t p :=
      ((vertical_smooth hf hn).add (hg p hq)).congr_of_eventuallyEq (h p hq hn)
    exact ⟨hm, hv.symm ▸ hm.add hw'⟩
  refine wedge_convergence J₄ hw hs (fourth_control hx S k μ j σ ha hz he ho b c) ?_
  obtain ⟨R, hR, M, hm, _, _, h⟩ :=
    fourth_control hx S k μ j σ ha hz he ho (J₄ b) (J₄ c)
  refine ⟨M, hm, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hR] with z hq hn
  obtain ⟨_, _, hb, hc, _⟩ := h z hq hn
  exact ⟨hb, hc⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
