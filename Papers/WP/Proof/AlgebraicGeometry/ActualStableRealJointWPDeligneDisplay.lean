import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneVariation

/-! The Deligne anomaly formula for relative displays with cutoffs around disjoint divisors. -/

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
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Physical.Liouville
open Relative
variable {ι : Type} [Fintype ι]
local notation "D" => ι → ContinuousMap ℂ ℝ

namespace Variation
open Relative.Density

variable {d : ℕ} {x : Model d} {C : Relative.Cover ι (Hermitian.J d) x}
    (f g t v : Relative.Field C) (A B : Relative.Curvature C) (u : Plane.Field (fibre C))

def onFibre : Plane.Field (fibre C) where
  val i := Relative.restrict x (f.val i)
  smooth i := (f.smooth i).comp (contDiff_const.prodMk contDiff_id)
  agree i j z hz := by
    have h := (f.agree i j z hz).self_of_nhds
    rw [Function.comp_apply, (C.change i j).fibre z hz] at h
    exact h

def density : D := fun i => ⟨A.vertical x i, A.continuous x i⟩

theorem weighted_height : (Display.full f A g).potential x =
    weighted (fibre C) (localHeight (onFibre f) (onFibre g) (density A)) := by
  rw [Display.read]
  rfl

theorem display_change
    (hA : ∀ i z, C.weight i i (x, z) ≠ 0 →
      B.vertical x i z - A.vertical x i z = hessian Radial.J (u.val i) 1 Complex.I z)
    (hf : ∀ i z, C.weight i i (x, z) ≠ 0 →
      t.val i (x, z) = f.val i (x, z) + u.val i z ∨
        ((Display.full v B t).slice x).residual i z = 0)
    (hg : ∀ i z, C.weight i i (x, z) ≠ 0 →
      v.val i (x, z) = g.val i (x, z) + u.val i z ∨
        ((Display.full f A g).slice x).residual i z = 0) :
    (Display.full t B v).potential x = (Display.full f A g).potential x +
      ∑ i, ∫ z, C.weight i i (x, z) * (u.val i z * (A.vertical x i z + B.vertical x i z)) := by
  rw [weighted_height, weighted_height]
  exact height_change (onFibre f) (onFibre g) (onFibre t) (onFibre v) u (density A)
    (density B) hA (fun i z h => (hf i z h).imp_right sub_eq_zero.mp)
      (fun i z h => (hg i z h).imp_right sub_eq_zero.mp)

end Variation

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
