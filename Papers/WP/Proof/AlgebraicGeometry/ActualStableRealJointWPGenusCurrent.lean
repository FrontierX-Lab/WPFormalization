import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveCurrent

/-! Semipositivity and the current representative in arbitrary genus. -/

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
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real
section
open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Relative Origin
open Extension

variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "d₄" => WP.dimension g n
local notation "c₄" => complexify (WP.dimension g n)
local notation "J₄" => Hermitian.J (WP.dimension g n)
local notation "V₄" => RealModel (WP.dimension g n)
local notation "ν₄" => markedMetric h₄

variable (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
    (hW : AdaptedWindows W) {i : Index (families hr)}
    {p : RealModel (WP.dimension g n)} (hp : p ∈ smoothOpen hr i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

theorem marked_current (hd : 0 < d₄) (hm : FlatAtSites h₄ (specialSites h₄) μ) :
    let N := markedScalar μ hW (flat_nodes h₄ hm)
    RepresentsCurrent h₄ ((2 * π ^ 2) • StableReal.Joint.logarithmic h₄)
      (fun j => extDeriv ((N.metrics.connections.potential 0).form j)) :=
  semipositive_current (markedScalar μ hW (flat_nodes h₄ hm))
    (fun _ _ h => marked_positive μ hW h (flat_nodes h₄ hm)) (marked_bounded μ hW hd hm)

theorem marked_log_representative (h : 2 < 2 * g + n) (hd : 0 < WP.dimension g n) :
    ∃ (ν : SourceMetric h) (_ : FlatAtSites h (specialSites h) ν)
      (A : NormalWindows (frames h)) (ha : AdaptedWindows A) (N : Scalar h 0),
        N.value = rawValue ν (Surface.uniformizes h) ha ∧
        (∀ j, ∀ y ∈ smoothOpen h j, Semipositive N j y) ∧
        RepresentsCurrent h ((2 * π ^ 2) • StableReal.Joint.logarithmic h)
          (fun j => extDeriv ((N.metrics.connections.potential 0).form j)) := by
  obtain ⟨ν,hν⟩ := thick_metric h
  obtain ⟨A,ha⟩ := adapted_windows (frames h) h
  exact ⟨ν,hν,A,ha,_,marked_scalar_raw ν ha (flat_nodes h hν),
    fun _ _ hy => marked_positive ν ha hy (flat_nodes h hν),marked_current ν ha hd hν⟩

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
