import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClasses
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing

/-! The same normalized finite-cover integral pairs the marked and logarithmic classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory

theorem compact (h : Valuative g n) : CompactSpace (domains hr).Orbits :=
  compact_of_valuative hr (domains hr) h

def fundamental (h : Valuative g n) : Top hr →ₗ[ℝ] ℝ := by
  let _ := compact hr h
  exact (Pieces.compactCover (comparisons hr)).pair (comparisons hr)

theorem fundamental_eq (h : Valuative g n) {N : ℕ} (U : (domains hr).FiniteCover N) :
    fundamental hr h = U.pair (comparisons hr) := by
  let _ := compact hr h
  exact U.pair_eq (comparisons hr) (Pieces.compactCover (comparisons hr))

theorem fundamental_mk (h : Valuative g n) {N : ℕ} (U : (domains hr).FiniteCover N)
    (β : (charts hr).C.closedForms (2 * WP.dimension g n)) :
    fundamental hr h (((charts hr).C.exactForms (2 * WP.dimension g n)).mkQ β) =
      ∑ k, ∫ z, (U.normalized (comparisons hr) k).realWeight z *
        β.val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))) := by
  rw [fundamental_eq hr h U]
  exact U.pair_mk (comparisons hr) β

def integrate (h : Valuative g n) : Carrier hr →ₗ[ℝ] ℝ :=
  (charts hr).C.integrateEven (WP.dimension g n) (fundamental hr h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
