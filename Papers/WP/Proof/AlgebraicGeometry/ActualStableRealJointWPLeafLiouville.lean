import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafReadFrame

/-! Liouville's equation for the actual log area on marked family patches. -/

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

theorem observed_metric (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hy : y ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i y).prestable.projection]
    (h : S.RegularSlice R₀ hx D₀ (atlas hr) (atlas hr₁) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget hr) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ t, (H) (y, z) ≠ (coords).point y ≫ (oldMark) t) :
    ContDiffAt ℝ ∞ (leafWeight N hx S k) (y, z) ∧ LeafGauge (leafWeight N hx S k) (y, z) := by
  obtain ⟨T⟩ := disk_system hr ((domains hr).curve i y)
  obtain ⟨r, hδ, hδ'⟩ := leaf_centre h hy T k hz ho
  let δ := h.sliceChange hy T k r
  have hv := observed_valid hp.self_of_nhds ho
  have ha : AnalyticAt ℂ δ z := h.analytic hy T k r hδ
  have hn : deriv δ z ≠ 0 := by
    have hh : (fderiv ℝ δ z).det ≠ 0 := h.jacobian hy T k r hδ
    have hm : |(fderiv ℝ δ z).det| = Complex.normSq (deriv δ z) := by
      rw [ha.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hm ▸ abs_pos.mpr hh)
  constructor
  · have hs := (N.smooth (D).i).contDiffAt ((valid_open hr₁ _).mem_nhds hv)
    exact (hs.log (N.positive _ _ hv).ne').comp _ (hl.contDiffAt.restrict_scalars ℝ)
  refine (leaf_read_frame N U hx S k hN (T.patch r) δ ha hn ?_ hδ' hl hv (leaf_arrow h hy T k r
    hδ hp)).2
  exact ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r hδ).1

def offSection (p : B) : Prop :=
  ∀ t, (H) p ≠ (coords).point p.1 ≫ (oldMark) t

theorem leaf_regular (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ p in 𝓝 (x, z), offSection hx S k p →
      ContDiffAt ℝ ∞ (leafWeight N hx S k) p ∧ LeafGauge (leafWeight N hx S k) p := by
  have hr' := S.regular_slices R₀ hx D₀ (atlas hr) (atlas hr₁)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (D).observes_near R₀ hx D₀ (atlas hr) (atlas hr₁) hd
  have hl := ((D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) hd).1
  have hy := continuous_fst.tendsto (x, z)
  filter_upwards [hy.eventually hr', hy.eventually (Patch.smooth_near hx inferInstance),
    (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz),
    ht.eventually_nhds, hl.eventually_analyticAt] with p hp hp' hs ht' hl' ho
  let _ := hp'.2
  exact observed_metric N U hx S k hN hp'.1 hp hs hl' ht' ho

theorem leaf_regular_near (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ p in 𝓝 (x, z), (∀ᶠ q in 𝓝 p, offSection hx S k q) →
      ContDiffAt ℝ ∞ (leafLog N hx S k) p ∧ Equation Z (asComplex (leafLog N hx S k)) p := by
  filter_upwards [(leaf_regular N U hx S k hN hz).eventually_nhds] with p hp ho
  have hm := ho.mp hp
  have ht := hm.mono fun _ h => h.1
  exact ⟨(local_leaf_metric ht hm.self_of_nhds.2).1, leaf_liouville ht (hm.mono fun _ h => h.2)⟩

theorem leaf_equation (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    Equation Z (asComplex (leafLog N hx S k)) (x, z) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₀ hx D₀ (atlas hr) (atlas hr₁) k hd t (ho t)
  exact ((leaf_regular_near N U hx S k hN hz).self_of_nhds he).2

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
