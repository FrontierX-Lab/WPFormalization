import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuffs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFinitePair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The one-cuff and connected two-cuff terms evaluated with compact coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def edgeSum (g : ℕ) (x y : ℝ) (L : List ℝ) :=
  ∑ d ∈ WP.degreeTuples g (L.length + 1),
    oneCoeff g L d * Moments.single (d 0) x y

def handleSum (g : ℕ) (x : ℝ) (L : List ℝ) :=
  ∑ d ∈ WP.degreeTuples g (L.length + 2),
    twoCoeff g L d * Moments.both (d 0) (d 1) x

theorem edge_integral (g : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) (L : List ℝ) :
    (∫ t, lifted g (t :: L) * fourMarkedNormalizedGap x y t ∂ray) = edgeSum g x y L := by
  simp_rw [lifted_one]
  exact Moments.single_sum hx y (WP.degreeTuples g (L.length + 1))
    (oneCoeff g L) (fun d => d 0)

theorem handle_integral (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) :
    (∫ t, ∫ s, lifted g (t :: s :: L) * fourMarkedNormalizedGap x 0 (t+s) ∂ray ∂ray) =
      handleSum g x L := by
  simp_rw [lifted_two]
  exact Moments.both_sum hx (WP.degreeTuples g (L.length + 2))
    (twoCoeff g L) (fun d => d 0) (fun d => d 1)

theorem edge_eq (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) (j : Fin L.length) :
    L.prod * edgeTerm paired g x L j =
      L.get j * edgeSum g x (L.get j) (L.eraseIdx j.val) := by
  rw [← edge_integral g hx,edgeTerm,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    have he : L.prod = L.get j * (L.eraseIdx j.val).prod := by
      rw [erase_prod L j.val j.isLt,getElem!_pos L j.val j.isLt]
      rfl
    dsimp only
    rw [lifted,List.prod_cons,he]
    ring

theorem handle_eq (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) :
    L.prod * handleTerm paired g x L = if g = 0 then 0 else handleSum (g-1) x L := by
  rw [handleTerm]
  split
  · exact mul_zero _
  rw [← handle_integral _ hx,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [lifted,List.prod_cons,List.prod_cons]
    ring

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
