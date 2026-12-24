import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLifted

/-! Hold the spectator lengths fixed and expand in either one or two active variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


theorem lifted_sum (g : ℕ) (L : List ℝ) :
    lifted g L =
      ∑ d ∈ WP.degreeTuples g L.length, coeff g d * oddProduct d L.get := by
  rw [lifted,stable]
  split
  · rw [paired,← weighted_value,← List.prod_ofFn,List.ofFn_get]
  next h =>
    simp [coeff,h]

theorem oddProduct_cons (L : List ℝ) (d : Fin (L.length + 1) → ℕ) (t : ℝ) :
    oddProduct d (t :: L).get =
      M (2 * d 0 + 1) t * oddProduct (fun i => d i.succ) L.get := by
  rw [oddProduct,Fin.prod_univ_succ]
  rfl

def oneCoeff (g : ℕ) (L : List ℝ) (d : Fin (L.length + 1) → ℕ) :=
  coeff g d * oddProduct (fun i => d i.succ) L.get

def twoCoeff (g : ℕ) (L : List ℝ) (d : Fin (L.length + 2) → ℕ) :=
  coeff g d * oddProduct (fun i => d i.succ.succ) L.get

theorem lifted_one (g : ℕ) (L : List ℝ) (t : ℝ) :
    lifted g (t :: L) =
      ∑ d ∈ WP.degreeTuples g (L.length + 1), oneCoeff g L d * M (2 * d 0 + 1) t := by
  rw [lifted_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [oneCoeff,oddProduct_cons]
  ring

theorem lifted_two (g : ℕ) (L : List ℝ) (t s : ℝ) :
    lifted g (t :: s :: L) = ∑ d ∈ WP.degreeTuples g (L.length + 2),
      twoCoeff g L d * (M (2 * d 0 + 1) t * M (2 * d 1 + 1) s) := by
  rw [lifted_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [twoCoeff,oddProduct_cons,oddProduct_cons]
  change coeff g d * (M (2 * d 0 + 1) t * (M (2 * d 1 + 1) s *
    oddProduct (fun i => d i.succ.succ) L.get)) = _
  ring

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
