import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickIdentity

/-! Pull the trinion bound back along an arbitrary pointed disk. -/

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
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric
variable (R : StableMarkedCurveFamily k₀ 0 n)
    [Smooth R.prestable.projection]
    (X : StableMarkedCurveFamily k₀ 0 (n + 1)) [Smooth X.prestable.projection]
    (E : retainedCurve h X ⟶ R)
    (L : AtMark X) (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (he : X.prestable.marks 0 ≫ E.iso.hom = D.point z)
local notation "h₀" => hyperbolicLog h V₀ (C := R)

include hz he in
theorem transfer_trinion :
    ∃ u : ℂ → ℂ, DifferentiableAt ℂ u 0 ∧ u 0 = z ∧ deriv u 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, L.D.point t ≫ E.iso.hom = D.point (u t)) ∧
      Real.exp (L.logArea h V₀) = Real.exp ((h₀) D z) * Complex.normSq (deriv u 0) := by
  let B := D.along (Groupoid.inv E)
  have hb : L.D.point 0 = B.point z := by
    rw [L.center]
    apply (cancel_mono E.iso.hom).mp
    rw [he,show B.point z = _ from Disk.along_point _ D _,Category.assoc]
    change _ = D.point z ≫ E.iso.inv ≫ E.iso.hom
    rw [Iso.inv_hom_id,Category.comp_id]
  have ht : (0 : ℂ) ∈ L.D.overlap B := ⟨mem_ball_self L.D.pos,z,hz,hb⟩
  let u := L.D.transfer B
  have hu : u 0 = z := L.D.transfer_eq B (mem_ball_self L.D.pos) hz hb
  refine ⟨u,(L.D.transfer_analytic B ht).differentiableAt,hu,disk_deriv L.D B ht,?_,?_⟩
  · filter_upwards [(L.D.overlap_open B).eventually_mem ht] with t ht'
    rw [(L.D.moves B ht').2,show B.point _ = _ from Disk.along_point _ D _,Category.assoc]
    change D.point (u t) ≫ E.iso.inv ≫ E.iso.hom = _
    rw [Iso.inv_hom_id,Category.comp_id]
  have ho (j : Fin n) : D.point (u 0) ≠ R.prestable.marks j := by
    rw [hu,← he,← E.marks]
    exact (cancel_mono E.iso.hom).not.mpr (free_position h (F := X) j)
  have ha := hyperbolic_change h V₀ V₀ (C := retainedCurve h X) (C' := R)
    L.D D (Groupoid.inv E) ht ho
  change Real.exp (L.logArea h V₀) = Real.exp ((h₀) D (u 0)) * _ at ha
  rw [hu] at ha
  exact ha

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
