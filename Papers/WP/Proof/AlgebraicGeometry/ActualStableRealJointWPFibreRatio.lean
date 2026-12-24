import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRegular

/-! Cancellation of the upper frame at the same point of a marked fibre. -/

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
variable {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    [Smooth C.prestable.projection] (D : Patch (forget hr) C)
    (U : UniformizesCurves hr) {z : ℂ}
local notation "A" => Deligne.Adjunction.atlas C
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A) q)
local notation "Q₁" => domains hr₁
local notation "sq" => hyperbolicSquare hr U D.i ∘ D.a

def fibreRatio (z : ℂ) := Real.log ((sq) z) - Real.log (μ.normSq D.i (D.a z))

theorem ratio_equal (E : Patch (forget hr) C) {w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r) (hw : w ∈ Metric.ball (0 : ℂ) E.disk.r)
    (he : D.disk.point z = E.disk.point w)
    (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j) :
    fibreRatio μ D U z = fibreRatio μ E U w := by
  have hc := Metric.ball_subset_closedBall hz
  have hc' := Metric.ball_subset_closedBall hw
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hc)
  let H := Vertical.overPoint (forget hr) E.i E.u (E.lands w) (E.projects w hc')
  have hb : B.point = H.point := (D.position z hc).trans (he.trans (E.position w hc').symm)
  obtain ⟨a, _, _⟩ := (B.point_iff H).mp hb
  let c := scalarOf (P := source hr) (i := D.i) (j := E.i) (x := D.a z) (y := E.a w) a 0
  have hm : μ.normSq D.i (D.a z) = Complex.normSq c * μ.normSq E.i (E.a w) := by
    have hm := metric_iso μ (D.lands z) (E.lands w) a (u := 1) (mul_one _)
    rw [Complex.normSq_one, mul_one, mul_comm] at hm
    unfold c
    rw [scalarOf, complexPointEval, Scheme.Hom.id_appTop, Category.id_comp]
    exact hm
  have ha := square_iso hr U (i := D.i) (j := E.i) (w := E.a w) a (patch_valid D hz ho)
  have hn : Complex.normSq c ≠ 0 :=
    left_ne_zero_of_mul (hm.symm.trans_ne (μ.positive _ _ (D.lands z)).ne')
  change (sq) z = Complex.normSq c * hyperbolicSquare hr U E.i (E.a w) at ha
  rw [fibreRatio, fibreRatio, ha, hm, Real.log_mul hn
    (square_positive hr U _ (patch_valid E hw (fun j h => ho j (he.trans h)))).ne',
    Real.log_mul hn (μ.positive _ _ (E.lands w)).ne', add_sub_add_left_eq_sub]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
