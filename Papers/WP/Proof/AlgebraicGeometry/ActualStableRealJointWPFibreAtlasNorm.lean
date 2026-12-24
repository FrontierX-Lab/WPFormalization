import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreFrameNorm

/-! Actual upper cotangent weights and the full isomorphism law on the smooth locus. -/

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

open Surface
variable (U : Surface.UniformizesCurves hr)
local notation "Q₁" => domains hr₁
local notation "Y₁" i:max z:max => Pieces.curve (Q₁) i z

def hyperbolicSquare (i : J₁) (z : Model d₁) : ℝ := by
  classical
  exact if h : Smooth (Y₁ i z).prestable.projection then
    let _ := h
    cotangentWeight hr U (F := Y₁ i z)
      (fibreFrame ((Q₁ i).coordinates.point z) ((Q₁ i).frames 0))
  else 0

theorem square_read (i : J₁) (z : Model d₁) [h : Smooth (Y₁ i z).prestable.projection] :
    hyperbolicSquare hr U i z =
      cotangentWeight hr U (F := Y₁ i z)
        (fibreFrame ((Q₁ i).coordinates.point z) ((Q₁ i).frames 0)) := by
  rw [hyperbolicSquare, dite_eq_left h]

theorem square_positive (i : J₁) {z : Model d₁} (hz : z ∈ valid hr₁ i) :
    0 < hyperbolicSquare hr U i z := by
  have h := hz.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [square_read]
  exact cotangentWeight_pos _ _ _

theorem square_iso {i j : J₁} {z w : Model d₁} (a : Y₁ i z ⟶ Y₁ j w)
    (hz : z ∈ valid hr₁ i) :
    hyperbolicSquare hr U i z =
      Complex.normSq (scalarOf (P := Q₁) a 0) * hyperbolicSquare hr U j w := by
  have h := hz.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have h' : Smooth (Y₁ j w).prestable.projection := by
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  rw [square_read, square_read, cotangentWeight_change hr U U (asIso a) _
    (fibreFrame ((Q₁ j).coordinates.point w) ((Q₁ j).frames 0)), fibreFrame_factor, scalarOf,
    complexPointEval, Scheme.Hom.id_appTop, Category.id_comp]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
