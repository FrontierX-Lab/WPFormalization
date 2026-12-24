import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRestoreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainPlot

/-! Limits of lifted analytic disks on the ordinary part remain algebraic plots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


open ComplexEtale.Sheet
local notation "α₀" => pullback.fst (pr) (v₀ x)
local notation "R₁" y:max => StableMarkedCurveFamily.prestable (Y₀ y)

theorem recover_plot {X : Scheme.{0}} {w : ℂ} {d : ℝ} (hd : 0 < d)
    {a c : ℂ → Point X} (hc : Plot c 0)
    (he : ∀ᶠ t in 𝓝 0, c t = a (Brody.expand w d t)) : Plot a w := by
  let b (z : ℂ) := (z - w) / (d : ℂ)
  have hb (z) : AnalyticAt ℂ b z := by unfold b; fun_prop
  have h₀ : b w = 0 := by simp [b]
  have ht := (hb w).continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨T,hT,j,u,hu,hu'⟩ := hc
  refine ⟨T,hT,j,u ∘ b,?_,?_⟩
  · filter_upwards [ht.eventually hu] with y hy q
    exact (hy q).comp (hb y)
  filter_upwards [ht.eventually (hu'.and he)] with y hy
  rw [Function.comp_apply,hy.1,hy.2,Brody.expand,show b y = (y - w) / (d : ℂ) from rfl]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  simp

include hx hu in
theorem plane_limit (w : ℂ) {d : ℝ} (hd : 0 < d) (b : I → ℂ → ℍ)
    (hb : ∀ᶠ j in L, ∀ t ∈ ball w d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (b j) t)
    (a : ℂ → Point X₀)
    (hc : ∀ t ∈ ball w d, Converges (fun j => plane h i (he j) (b j t)) L (a t)) :
    Plot a w := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  let _ : IsClosedImmersion (v₀ x) := isClosedImmersion_of_comp_eq_id κ₀ _
    ((domains h i).coordinates.ground_eq hx)
  let q := Brody.expand w (d / 2)
  have hq (z) (hz : z ∈ closedBall (0 : ℂ) 1) : q z ∈ ball w d := by
    have hz' := closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz
    have ht := Brody.expand_zero (x := w) (half_pos hd) hz'
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  let D (j : I) (t : ℂ) := plane h i (he j) (b j (q t))
  obtain ⟨c,hc'⟩ := compact_disk (base) (κ₀) l h (near_base h i l u hx hu) D (by
    filter_upwards [near_ground h i l u hx hu,hb] with j hj hj' z hz
    refine ⟨?_,?_,plane_base h i (he j) _,plane_ordinary h i (he j) _⟩
    · have hh : Plot (fun y => plane h i (he j) (b j y)) (q z) := by
        let f := oldChart h (he j) ∘ b j
        refine (surface_plot h (F := f) (z := q z) ?_).post (pullback.fst pr (v₀(u j)))
        filter_upwards [isOpen_ball.eventually_mem (hq z hz)] with y hy
        exact (oldChart_smooth h (he j) _).comp y (hj' y hy)
      exact Plot.expand_disk (x := w) (r := d / 2) hh
    rw [← Category.assoc]
    exact (congrArg (fun t => t ≫ κ₀) (plane_base h i (he j) _)).trans hj)
  refine recover_plot (half_pos hd) hc'.self_of_nhds.1 ?_
  filter_upwards [hc',closedBall_mem_nhds (0 : ℂ) one_pos] with z hz hz'
  have hl := hz.2.2.1.along (t := fun j => (j,z)) (tendsto_id.prodMk tendsto_const_nhds)
  exact hl.unique pr (hc (q z) (hq z hz'))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
