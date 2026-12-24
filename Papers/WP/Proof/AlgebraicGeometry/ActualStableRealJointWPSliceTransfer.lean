import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceKernel

/-! The metric term transforms by the absolute Jacobian away from the marked point. -/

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


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

local notation "FibreBase" => Model d₀ × ℂ
local notation "Upper" => domains hr₁
open Metric
local notation "patchFn" T:max l:max h:max =>
  Patch.sheet (System.patch T l) R₀ h D₀ (atlas hr) (atlas hr₁)

theorem kernel_change
    (hx : x ∈ smoothOpen hr i) (T : Sys) (l : Fin T.size)
    {b : J₁} (f : FibreBase → Model d₁) {z : ℂ} {δ : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (c₀ x, z)) (hd : AnalyticAt ℂ δ z)
    (hi : f (c₀ x, z) ∈ (source hr b).coordinates.domain)
    (ht : δ z ∈ closedBall (0 : ℂ) (T.disk l).r)
    (hn : δ z ≠ 0)
    (ha : letI := hx.2
          ∀ᶠ w in 𝓝 z, Nonempty ((Upper).curve b (f (c₀ x, w)) ⟶
            (Upper).curve (T.patch l).i ((patchFn T l hx.1) (c₀ x, δ w)))) :
    letI := hx.2
    sliceKernel μ N b f (c₀ x, z) =
      |(fderiv ℝ δ z).det| *
        sliceKernel μ N (T.patch l).i (patchFn T l hx.1) (c₀ x, δ z) := by
  let _ := hx.2
  let g := (T.patch l).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  obtain ⟨hg, hv⟩ := (T.patch l).sheet_near R₀ hx.1 D₀ (atlas hr) (atlas hr₁) ht
  have ha' : ∀ᶠ w in 𝓝 z, Nonempty ((Upper).curve b (f (c₀ x, w)) ⟶
      (Upper).curve (T.patch l).i (g (c₀ x, δ w))) := ha
  have ht' := sheet_valid hx T l ht hn
  have hl := over_valid (hr := hr) (((select hr).choose b).inside hi) ht'
    ha'.self_of_nhds
  obtain ⟨j, hj, hj'⟩ :=
    ((kernel_stable μ N f hl).and (kernel_stable μ N g ht')).exists
  have he (m : SourceMetric hr) :=
    slice_vertical (i := b) R₀ D₀ (atlas hr) (atlas hr₁) m hf hi hd hx.1 T l ht ha'
  have hq := slice_ratio (i := b) (r := (T.patch l).i) μ (approximation N j) hf hg hd hi
    hv.self_of_nhds.1 ha'
  rw [← hj, ← hj', hq, he μ, he (approximation N j)]
  unfold verticalReading
  dsimp only [g]
  ring

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
