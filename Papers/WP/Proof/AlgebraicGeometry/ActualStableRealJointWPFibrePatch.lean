import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreFormula

/-! On the interior patch the upper metric equals the quotient of vertical test jets. -/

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

theorem patch_formula (q : C.prestable.curve) (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j)
    (h : ⊤ ≤ D.disk.point z ⁻¹ᵁ (W' q)) (t : Γ(C.prestable.curve, W' q))
    (ht : deriv (D.disk.readOn t) z ≠ 0) :
    let c := D.disk.readOn (jetFunction (C := C) q t) z * D.scalar q z
    c ≠ 0 ∧ (sq) z =
      Complex.normSq (deriv (D.disk.readOn t) z / c) /
        (2 * Real.exp (hyperbolicLog hr U D.disk z)) := by
  have hc := Metric.ball_subset_closedBall hz
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hc)
  have hB : B.point = D.disk.point z := D.position z hc
  have hb : ∀ j, B.point ≠ C.prestable.marks j := fun j e => ho j (hB.symm.trans e)
  have : IsIso B.contract := B.unchanged hb
  have hh : ⊤ ≤ B.point ⁻¹ᵁ (W' q) := hB.symm ▸ h
  have hu : Smooth ((Q₁).curve D.i (D.a z)).prestable.projection := by
    change Smooth B.source.prestable.projection
    rw [← B.over_base]
    infer_instance
  have ha := fresh_formula hr B hb ((Q₁ D.i).frames 0) q U D.disk hz hB hh t ht
  dsimp only [Function.comp_apply]
  rw [square_read, D.scalar_eq q z (D.projects z hc) hh]
  exact ha

theorem patch_valid (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j) :
    D.a z ∈ valid hr₁ D.i := by
  have hc := Metric.ball_subset_closedBall hz
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hc)
  have hB : B.point = D.disk.point z := D.position z hc
  have : IsIso B.contract := B.unchanged (fun j e => ho j (hB.symm.trans e))
  have hu : Smooth B.source.prestable.projection := by
    rw [← B.over_base]
    infer_instance
  change complexify d₁ ((complexify d₁).symm (D.a z)) ∈
      (domains hr₁ D.i).coordinates.domain ∧
    Smooth ((domains hr₁).curve D.i
      (complexify d₁ ((complexify d₁).symm (D.a z)))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨((select hr).choose D.i).inside (D.lands z), hu⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
