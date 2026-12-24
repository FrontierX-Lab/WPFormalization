import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourCentred

/-! Joint curvature and cusp data in a single set of coordinates. -/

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

local notation "Z" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)

theorem fourth_family_ratio (μ : SourceMetric h₄)
    (t : Fin 4) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ σ : Model d₄ → ℂ, AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, CompleteCusp (fun w => centredLog fourMetric hx S k σ (y, w)) 0) ∧
      (∃ f : B → ℝ, ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ∞ f p ∧ (p.2 ≠ 0 →
        centredRatio fourMetric hx S k σ μ p = -centredLog fourMetric hx S k σ p -
          2 * Real.log ‖p.2‖ + f p)) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ 0 →
        ContDiffAt ℝ ∞ (centredLog fourMetric hx S k σ) p ∧
          Equation Z (asComplex (centredLog fourMetric hx S k σ)) p ∧
          ∀ u v : B, hessian K (fun q => leafWeight fourMetric hx S k (q.1, σ q.1 + q.2)) u v p =
            -hessian K (centredLog fourMetric hx S k σ) u v p := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  refine ⟨σ, ha, hz, centred_cusp fourMetric U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he,
    centred_ratio fourMetric U₄ hx S k σ ha hz ho μ (fun _ _ _ => rfl) t he, ?_⟩
  have hc := centred_metric fourMetric U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  filter_upwards [hc.eventually_nhds, fourth_centred hx S k σ ha hz ho] with p hp hq hn
  have hu : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
    (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.eventually_mem
      (show p.2 ∈ ({0} : Set ℂ)ᶜ from hn))
  have hs := hu.mp hp
  have ht := hs.mono fun _ h => h.1
  refine ⟨ht.self_of_nhds, ?_, hq hn⟩
  refine ⟨ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
    (fun _ => Complex.conj_ofReal _), ?_⟩
  filter_upwards [ht.eventually_nhds, hs] with y hy hy'
  exact frozen_identity hy hy'.2.choose_spec

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
