import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafSlope

/-! Transport of the exact simple-pole frame to each moving marked fibre. -/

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

theorem marked_leaf_frame (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hy : y ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i y).prestable.projection]
    (h : S.RegularSlice R₀ hx D₀ (atlas hr) (atlas hr₁) y)
    (T : Forget.Fibre.System (forget hr) ((domains hr).curve i y))
    (r : Fin T.size) (he : z ∈ (h.sliceChange hy T k r).source)
    (t : Fin n) (hm : (T.disk r).point (h.sliceChange hy T k r z) = (Y').prestable.marks t)
    (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget hr) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ w in 𝓝[≠] z, offSection hx S k (y, w)) :
    let δ := h.sliceChange hy T k r
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a z ∧ a z ≠ 0 ∧ AnalyticAt ℂ b z ∧ b z ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] z, leafWeight N hx S k (y, w) = Real.log (Complex.normSq (a w) *
        (Complex.normSq (b w / δ w) / (2 * Real.exp (hyperbolicLog hr U (T.disk r) (δ w))))) := by
  let δ := h.sliceChange hy T k r
  let E := T.patch r
  have ha : AnalyticAt ℂ δ z := h.analytic hy T k r he
  have hd := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r he).1
  have hd' := ball_subset_closedBall hd
  have h₀ : δ z = 0 := E.isolated _ hd' t hm
  have hf : AnalyticAt ℂ (fun w => (L) (y, w)) z := hl.comp (analyticAt_const.prod analyticAt_id)
  let f := fun w => (L) (y, w)
  have hi := ((select hr).choose (D).i).inside hp.self_of_nhds.choose
  have hj := ((select hr).choose E.i).inside (E.lands (δ z))
  have hg := (E.analytic (δ z) hd').comp ha
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := arrow_germ_total R₁ hf hg hi hj (leaf_arrow h hy T k r he hp)
  let χ := (Pieces.line R₁ 0).changeFrame a
  have hχ : AnalyticAt ℂ χ (f z) := change_holomorphic R₁ 0 a (f z) h₃
  have hm' : E.disk.point 0 = (Y').prestable.marks t := by rw [← h₀]; exact hm
  obtain ⟨c, hc, hc', hc''⟩ := cusp_frame E U t hm'
  rw [← h₀] at hc
  have hc₀ : c (δ z) ≠ 0 := by rw [h₀]; exact hc'
  refine ⟨χ ∘ f, c ∘ δ, hχ.comp hf, (Pieces.line R₁ 0).nonzero a _ h₃, hc.comp ha, hc₀, ?_⟩
  have hn : deriv δ z ≠ 0 := by
    have hh : (fderiv ℝ δ z).det ≠ 0 := h.jacobian hy T k r he
    have hu : |(fderiv ℝ δ z).det| = Complex.normSq (deriv δ z) := by
      rw [ha.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hu ▸ abs_pos.mpr hh)
  have hf' : Tendsto (fun w => (y, w)) (𝓝[≠] z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ht := ha.differentiableAt.hasDerivAt.tendsto_nhdsNE hn
  rw [h₀] at ht
  filter_upwards [ho, hf'.eventually hp, ht.eventually hc'', h₄.filter_mono nhdsWithin_le_nhds,
    (hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem h₃)).filter_mono
      nhdsWithin_le_nhds] with w hw hp' hw' hq hu
  have hk := observed_valid hp' hw
  change hyperbolicSquare hr U E.i (E.a (δ w)) = _ at hw'
  change a.branch.change (f w) = E.a (δ w) at hq
  change Real.log (N.normSq (D).i (f w)) = _
  rw [hN _ _ hk]
  rw [← h₁] at hk
  have hs := square_compatible hr U a _ hu hk
  rw [← h₂, ← hq] at hw'
  rw [← h₁, hs, hw']
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
