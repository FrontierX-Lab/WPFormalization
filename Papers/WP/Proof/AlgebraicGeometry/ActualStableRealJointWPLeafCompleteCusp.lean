import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMeets

/-! Complete cusp asymptotics in each moving ordinary leaf at its old marking. -/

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

open scoped Classical in
theorem leaf_cusp (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hy : y ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i y).prestable.projection]
    (h : S.RegularSlice R₀ hx D₀ (atlas hr) (atlas hr₁) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (t : Fin n) (ht : (H) (y, z) = (coords).point y ≫ (oldMark) t)
    (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget hr) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ w in 𝓝[≠] z, offSection hx S k (y, w)) :
    CompleteCusp (fun w => if w = z then 0 else leafLog N hx S k (y, w)) z := by
  obtain ⟨T⟩ := disk_system hr ((domains hr).curve i y)
  obtain ⟨r, he, hm⟩ := meets_mark hx S k hy h T hz t ht
  let δ := h.sliceChange hy T k r
  have ha : AnalyticAt ℂ δ z := h.analytic hy T k r he
  have hn : deriv δ z ≠ 0 := by
    have hh : (fderiv ℝ δ z).det ≠ 0 := h.jacobian hy T k r he
    have hu : |(fderiv ℝ δ z).det| = Complex.normSq (deriv δ z) := by
      rw [ha.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hu ▸ abs_pos.mpr hh)
  have hd := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r he).1
  have hc := hyperbolic_cusp hr U (T.disk r) hd t hm
  refine complete_pull ha hn hc (ite_eq_left rfl) ?_
  have hf : Tendsto (fun w => (y, w)) (𝓝[≠] z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hg := ha.differentiableAt.hasDerivAt.tendsto_nhdsNE hn
  filter_upwards [self_mem_nhdsWithin, ho, hg.eventually self_mem_nhdsWithin,
    hf.eventually hl.eventually_analyticAt, hf.eventually hp.eventually_nhds,
    (δ.open_source.eventually_mem he).filter_mono nhdsWithin_le_nhds]
    with w hw hw' hδ h₁ h₂ hs
  rw [ite_eq_right (show w ≠ z from hw)]
  have ht' := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r hs).1
  have ho' : ∀ j, (T.disk r).point (δ w) ≠ (Y').prestable.marks j := by
    intro j hj
    exact hδ (((T.patch r).isolated _ (ball_subset_closedBall ht') j hj).trans
      ((T.patch r).isolated _ (ball_subset_closedBall hd) t hm).symm)
  have ha' : AnalyticAt ℂ δ w := h.analytic hy T k r hs
  have hn' : deriv δ w ≠ 0 := by
    have hh : (fderiv ℝ δ w).det ≠ 0 := h.jacobian hy T k r hs
    have hu : |(fderiv ℝ δ w).det| = Complex.normSq (deriv δ w) := by
      rw [ha'.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hu ▸ abs_pos.mpr hh)
  exact (leaf_read_frame N U hx S k hN (T.patch r) δ ha' hn' ht' ho' h₁
    (observed_valid h₂.self_of_nhds hw') (leaf_arrow h hy T k r hs h₂)).1

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
