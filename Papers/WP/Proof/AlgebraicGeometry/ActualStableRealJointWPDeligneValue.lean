import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricKappa
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundedCuff

/-! The zero-length potential from the actual normalized Deligne fibre heights. -/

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

variable {hr} (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
  (hW : AdaptedWindows W)

def deligneValue (i : Idx) (x : V) : ℝ := by
  classical
  exact if h : x ∈ smoothOpen hr i then
    let _ := h.2
    2 * π ^ 2 * Real.log (smoothNorm R₀ h.1 D₀ (atlas hr) (atlas hr₁) μ
      (forget hr) hW.geometric)
  else 0

theorem deligneValue_eq (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    let _ := hx.2
    deligneValue μ hW i x =
      2 * π ^ 2 * Real.log (smoothNorm R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
        (forget hr) hW.geometric) := by
  rw [deligneValue, dite_eq_left hx]

theorem deligneValue_change (a : Arrow R₀) (z : Model d₀)
    (hz : z ∈ (diagram R₀).overlap a)
    (hs : (c₀).symm z ∈ smoothOpen hr a.i) :
    deligneValue μ hW a.i ((c₀).symm z) =
      deligneValue μ hW a.j ((c₀).symm (a.branch.change z)) +
        2 * π ^ 2 * normJump hr (detLine R₀ (frames hr)) a z := by
  have ha := a.branch.source hz
  have hb := a.branch.target (a.branch.change.map_source hz)
  obtain ⟨e, he⟩ := exists_iso_of_point ha hb (a.branch.left z hz) (a.branch.right z hz)
  have h₁ := hs.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₁
  have h₂ := smooth_transfer e h₁
  have ht : (c₀).symm (a.branch.change z) ∈ smoothOpen hr a.j := by
    change c₀ ((c₀).symm (a.branch.change z)) ∈ (domains hr a.j).coordinates.domain ∧
      Smooth ((domains hr).curve a.j (c₀ ((c₀).symm (a.branch.change z)))).prestable.projection
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hb, h₂⟩
  have h := smoothNorm_change R₀ hb D₀ (atlas hr) (atlas hr₁) μ ha e (forget hr)
    hW.geometric hW.geometric
  rw [← detFactor_point ha hb e (frames hr) he] at h
  rw [deligneValue_eq μ hW _ hs, deligneValue_eq μ hW _ ht]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [h, Real.log_mul, mul_add, add_comm]
  · rfl
  · exact (Complex.normSq_pos.mpr ((detLine R₀ (frames hr)).nonzero a z hz)).ne'
  exact (smoothNorm_pos R₀ hb D₀ (atlas hr) (atlas hr₁) μ (forget hr) hW.geometric).ne'

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
