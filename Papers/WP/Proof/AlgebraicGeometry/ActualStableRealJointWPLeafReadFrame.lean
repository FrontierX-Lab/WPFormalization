import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafReading

/-! The transformed vertical Chern density agrees with the re-centred hyperbolic area. -/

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

theorem leaf_weight_smooth {p : B} (hl : AnalyticAt ℂ (L) p) (hv : (L) p ∈ valid hr₁ (D).i) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (leafWeight N hx S k) q := by
  filter_upwards [hl.eventually_analyticAt, hl.continuousAt.eventually
    ((valid_open hr₁ (D).i).eventually_mem hv)] with q hq ht
  have hs := (N.smooth (D).i).contDiffAt ((valid_open hr₁ _).mem_nhds ht)
  exact (hs.log (N.positive _ _ ht).ne').comp _ (hq.contDiffAt.restrict_scalars ℝ)

theorem leaf_read_frame (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    [Smooth ((domains hr).curve i y).prestable.projection]
    (E : Patch (forget hr) ((domains hr).curve i y)) (δ : ℂ → ℂ)
    (hδ : AnalyticAt ℂ δ z) (hn : deriv δ z ≠ 0)
    (ht : δ z ∈ ball (0 : ℂ) E.disk.r) (ho : ∀ r, E.disk.point (δ z) ≠ (Y').prestable.marks r)
    (hl : AnalyticAt ℂ (L) (y, z)) (hv : (L) (y, z) ∈ valid hr₁ (D).i)
    (hh : ∀ᶠ w in 𝓝 z, Nonempty ((Q₁).curve (D).i ((L) (y, w)) ⟶ (Q₁).curve E.i (E.a (δ w)))) :
    leafLog N hx S k (y, z) = hyperbolicLog hr U E.disk (δ z) +
      Real.log (Complex.normSq (deriv δ z)) ∧ LeafGauge (leafWeight N hx S k) (y, z) := by
  let f := fun w => (L) (y, w)
  have hf : AnalyticAt ℂ f z := hl.comp (analyticAt_const.prod analyticAt_id)
  have hg := (E.analytic (δ z) (ball_subset_closedBall ht)).comp hδ
  have hi : f z ∈ (domains hr₁ (D).i).coordinates.domain := by
    have h := hv.1
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  have hj := ((select hr).choose E.i).inside (E.lands (δ z))
  obtain ⟨a, ha, hb, hc, hd⟩ := arrow_germ_total R₁ hf hg hi hj hh
  let χ := (Pieces.line R₁ 0).changeFrame a
  have hχ : AnalyticAt ℂ χ (f z) := change_holomorphic R₁ 0 a (f z) hc
  obtain ⟨c, h₁, h₂, he⟩ := ordinary_frame E U ht ho
  obtain ⟨b, h₃⟩ := hyperbolic_regular hr U E.disk ht ho
  refine leaf_read_pullback (a := hyperbolicLog hr U E.disk) (b := b) (c := fun w => χ (f w) * c
    (δ w))
    (leaf_weight_smooth N hx S k hl hv) hδ hn ((hχ.comp hf).mul (h₁.comp hδ)) (mul_ne_zero
      ((Pieces.line R₁ 0).nonzero a _ hc) h₂)
    ?_ ?_
  · have ht' : ∀ᶠ w in 𝓝 (δ z), w = 0 → δ z = 0 := by
      by_cases hu : δ z = 0
      · exact Eventually.of_forall fun _ _ => hu
      filter_upwards [isOpen_compl_singleton.eventually_mem
        (show δ z ∈ ({0} : Set ℂ)ᶜ from hu)] with w hw
      exact fun h => (hw h).elim
    filter_upwards [h₃, isOpen_ball.eventually_mem ht, ht'] with w hw hw' hy
    have hs : ∀ j, E.disk.point w ≠ (Y').prestable.marks j := by
      intro j h
      have hj' := E.isolated w (ball_subset_closedBall hw') j h
      exact ho j (by rw [hy hj', ← hj']; exact h)
    exact ⟨hyperbolic_smooth E U hw' hs, hw.1, hw.2.2.1⟩
  filter_upwards [hδ.continuousAt.eventually he, hd, hf.continuousAt.eventually
    (a.branch.change.open_source.eventually_mem hc),
    hf.continuousAt.eventually ((valid_open hr₁ (D).i).eventually_mem hv)] with w hw hq hm hk
  change hyperbolicSquare hr U E.i (E.a (δ w)) = _ at hw
  change a.branch.change (f w) = E.a (δ w) at hq
  change Real.log (N.normSq (D).i (f w)) = _
  rw [hN _ _ hk]
  rw [← ha] at hk
  have hs := square_compatible hr U a _ hm hk
  rw [← hb, ← hq] at hw
  rw [← ha, hs, hw, Complex.normSq_mul, mul_div_assoc]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
