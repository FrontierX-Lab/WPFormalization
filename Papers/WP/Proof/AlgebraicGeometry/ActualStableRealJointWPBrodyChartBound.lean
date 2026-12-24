import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyFrameBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSphereUpper

/-! Uniform comparison on compact sets disjoint from the special sites. -/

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

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Clutch.Contract Extension Surface.Variation
variable (V₀ : UniformizesCurves hr) (M : SourceMetric hr)

local notation "I₁" => Index (families (stable_succ hr))
local notation "F₁" => forget hr

theorem regular_chart (j : I₁) {z : Model d₁} (hz : z ∈ (Q j).coordinates.domain)
    (hn : (Q).orbit ⟨j, z, hz⟩ ∉ specialSites hr) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 z, Smooth ((Q).curve j y).prestable.projection →
      Real.log (hyperbolicSquare hr V₀ j y) - Real.log (M.normSq j y) ≤ b := by
  let A := (F₁).fixed j hz (𝟙 _)
  have h₁ : (F₁).regularPoint j z hz :=
    not_not.mp fun h' => hn (Or.inl (((F₁).mem_nodeLocus j hz).mpr h'))
  have hk := A.keeps_regular h₁ (fun t he =>
    hn (Or.inr (mem_iUnion.mpr ⟨t,((F₁).mem_retainedSite t j hz).mpr
      ((A.point_eq_iff t).mp he)⟩)))
  let _ := (Q j).affine
  let _ := ((Q).family j).noetherian
  let p := (Q j).coordinates.point
  have ha : AnalyticPoints p z := (Q j).coordinates.analytic z hz
  have hu : PointLimit p (𝓝 z) (p z) := fun s => (ha.self_of_nhds s).continuousAt
  obtain ⟨K,hK⟩ := frame_bound hr ((Q).family j).family ((Q j).frames 0)
    ((Q).family j).ground V₀ hk ((Q j).coordinates.ground_eq hz) hu
    (((Q j).coordinates.isOpen.eventually_mem hz).mono fun _ hy =>
      (Q j).coordinates.ground_eq hy)
  have hm := (M.smooth j).continuousOn.continuousAt ((Q j).coordinates.isOpen.mem_nhds hz)
  have hp := M.positive j _ hz
  have hc := (hm.log hp.ne').tendsto.eventually
    (lt_mem_nhds (show Real.log (M.normSq j z) - 1 < Real.log (M.normSq j z) by linarith))
  refine ⟨Real.log K - (Real.log (M.normSq j z) - 1),?_⟩
  filter_upwards [hK,hc] with y hy hy' hs
  let _ : Smooth (cartesianStableFamily ((Q).family j).family (p y)).prestable.projection := hs
  let _ : Smooth ((domains hr₁).curve j y).prestable.projection := hs
  rw [square_read]
  exact sub_le_sub (Real.log_le_log (cotangentWeight_pos hr V₀ _) hy) (le_of_lt hy')

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
