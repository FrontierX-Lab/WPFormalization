import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafRatio

/-! A common analytic centring for the actual Liouville density and Deligne log ratio. -/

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


open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

variable (μ : SourceMetric hr)

theorem centred_family_ratio (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U
  i z)
    (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ σ : Model d₀ → ℂ, AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, CompleteCusp (fun w => centredLog N hx S k σ (y, w)) 0) ∧
      (∃ f : B → ℝ, ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ∞ f p ∧ (p.2 ≠ 0 →
        centredRatio N hx S k σ μ p = -centredLog N hx S k σ p - 2 * Real.log ‖p.2‖ + f p)) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ 0 →
        ContDiffAt ℝ ∞ (centredLog N hx S k σ) p ∧
          Equation Z (asComplex (centredLog N hx S k σ)) p := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  refine ⟨σ, ha, hz, centred_cusp N U hx S k σ ha hz ho hN t he,
    centred_ratio N U hx S k σ ha hz ho μ hN t he, ?_⟩
  have hc := centred_metric N U hx S k σ ha hz ho hN
  filter_upwards [hc.eventually_nhds] with p hp hn
  have hu : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
    (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.eventually_mem
      (show p.2 ∈ ({0} : Set ℂ)ᶜ from hn))
  have hs := hu.mp hp
  have ht := hs.mono fun _ h => h.1
  refine ⟨ht.self_of_nhds, ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
    (fun _ => Complex.conj_ofReal _), ?_⟩
  filter_upwards [ht.eventually_nhds, hs] with y hy hy'
  exact frozen_identity hy hy'.2.choose_spec

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
