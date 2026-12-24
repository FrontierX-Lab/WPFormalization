import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickBoundary

/-! Global uniform lower bound for the logarithmic norm ratio on all smooth fibres. -/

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

local notation "D₁" => WP.dimension g (n + 1)
local notation "d₊" => WP.dimension g (n + 1)
local notation "c₁" => complexify (WP.dimension g (n + 1))


theorem chart_bound (j : J₁) {z : Model d₁} (hz : z ∈ (Q j).coordinates.domain) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 z, Smooth ((Q).curve j y).prestable.projection →
      b ≤ Real.log (hyperbolicSquare hr U j y) - Real.log (μ.normSq j y) := by
  obtain ⟨b,hb,hy⟩ := MarkDisk.uniform_disk (P := Q) (j := j) hz U
  have hm := (μ.smooth j).continuousOn.continuousAt ((Q j).coordinates.isOpen.mem_nhds hz)
  have hp := μ.positive j _ hz
  obtain ⟨K,hK⟩ := ((hm.log hp.ne').tendsto).eventually
    (gt_mem_nhds (show Real.log (μ.normSq j z) < Real.log (μ.normSq j z) + 1 by linarith))
      |>.exists_mem
  refine ⟨Real.log b - (Real.log (μ.normSq j z) + 1),?_⟩
  filter_upwards [hy,hK.1] with w hw hw' hsm
  have h' : Smooth ((domains hr₁).curve j w).prestable.projection := hsm
  rw [square_read]
  exact sub_le_sub (Real.log_le_log hb (hw hsm)) (le_of_lt (hK.2 w hw'))

theorem chart_same (j l : J₁) {z w : Model d₁}
    (hz : z ∈ (Q j).coordinates.domain) (hw : w ∈ (Q l).coordinates.domain)
    (a : (Q).curve j z ⟶ (Q).curve l w)
    [Smooth ((Q).curve j z).prestable.projection] :
    Real.log (hyperbolicSquare hr U j z) - Real.log (μ.normSq j z) =
      Real.log (hyperbolicSquare hr U l w) - Real.log (μ.normSq l w) := by
  have hv {i : J₁} {y : Model d₁} (hy : y ∈ (Q i).coordinates.domain)
      (hs : Smooth ((Q).curve i y).prestable.projection) : y ∈ valid hr₁ i := by
    change c₁ ((c₁).symm y) ∈ (domains hr₁ i).coordinates.domain ∧
      Smooth ((domains hr₁).curve i (c₁ ((c₁).symm y))).prestable.projection
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨((select hr).choose i).inside hy,hs⟩
  have hs : Smooth ((Q).curve l w).prestable.projection := by
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  let c := scalarOf (P := Q) (i := j) (j := l) (x := z) (y := w) a 0
  have hm : μ.normSq j z = Complex.normSq c * μ.normSq l w := by
    have hm := metric_iso μ hz hw a (u := 1) (mul_one _)
    rw [Complex.normSq_one,mul_one,mul_comm] at hm
    unfold c
    rw [scalarOf,complexPointEval,Scheme.Hom.id_appTop,Category.id_comp]
    exact hm
  have ha := square_iso hr U (i := j) (j := l) (w := w) a (hv hz inferInstance)
  have hn : Complex.normSq c ≠ 0 :=
    left_ne_zero_of_mul (hm.symm.trans_ne (μ.positive j z hz).ne')
  change hyperbolicSquare hr U j z = Complex.normSq c * hyperbolicSquare hr U l w at ha
  rw [ha,hm,Real.log_mul hn (square_positive hr U l (hv hw hs)).ne',
    Real.log_mul hn (μ.positive l w hw).ne',add_sub_add_left_eq_sub]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
