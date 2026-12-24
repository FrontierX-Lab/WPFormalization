import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspJointControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourCentred
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafNativeSectionDisk

/-! The integrable annular majorant on the genuine moving marked genus-zero chart. -/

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

theorem fourth_control (μ : SourceMetric h₄)
    (j : Fin (qₙ + 3)) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) j)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) (b c : Model d₄) :
    let v := fun p : B => leafWeight N₄ hx S k (p.1, σ p.1 + p.2)
    let t := centredRatio N₄ hx S k σ μ
    ∃ R > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ G : ℂ → ℝ, IntegrableOn G (closedBall (0 : ℂ) R) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → 0 ≤ G z ∧
        ‖hessian (K) v (hor b) (hor c) (x,z)‖ ≤ M ∧
        ‖dir (hor b) t (x,z)‖ ≤ M ∧ ‖dir (hor c) t (x,z)‖ ≤ M ∧
        ∀ d : ℂ, d = 1 ∨ d = Complex.I →
          (hessian (K) v (hor b) (ver (Model d₄) d) (x,z))^2 ≤ G z ∧
          (hessian (K) v (hor c) (ver (Model d₄) d) (x,z))^2 ≤ G z ∧
          (dir (ver (Model d₄) d) t (x,z))^2 ≤ G z ∧
          ∀ n : ℕ, (dir (ver (Model d₄) d) (cut n) (x,z))^2 ≤ G z ∧
            ‖hessian (K) (cut n) A₄ B₄ (x,z)‖ * ‖t (x,z)‖ ≤ G z := by
  obtain ⟨T, f, hT, hu, hc, hf, h⟩ :=
    native_section_disk N₄ U₄ hx S k (fun _ _ _ => rfl) μ j σ ha hz he ho
  have hT' : ∀ᶠ p in 𝓝 (o), p ∈ closedBall (o) T := closedBall_mem_nhds (o) hT
  exact joint_control J₄ hT hu hc
    (hT'.mono hf)
    (hT'.mono h)
    (fourth_centred hx S k σ ha hz ho) b c

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
