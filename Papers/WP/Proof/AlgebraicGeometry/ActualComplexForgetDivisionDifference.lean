import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionSeries
/-! The divided difference has an analytic extension at the diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (p : FormalMultilinearSeries ℂ E ℂ) (v : E)

def segment (x y : E) (k : ℕ) (j : Fin (n + 1)) : E :=
  if j.val < k then x else y

theorem step (x y : E) (t : ℂ) (h : x - y = t • v) (i : Fin (n + 1)) :
    p (n + 1) (segment x y (i.val + 1)) - p (n + 1) (segment x y i.val) =
      t * term p v i (fun _ => (x, y)) := by
  let B := fun j : Fin n => branch i j (x, y)
  have hx : i.insertNth x B = segment x y (i.val + 1) := by
    refine Fin.insertNth_eq_iff.mpr ⟨by simp [segment], ?_⟩
    funext j
    have hn := (Fin.val_ne_of_ne (i.succAbove_ne j))
    change branch i j (x, y) = segment x y (i.val + 1) (i.succAbove j)
    unfold branch segment
    split <;> split <;> first | rfl | omega
  have hy : i.insertNth y B = segment x y i.val := by
    refine Fin.insertNth_eq_iff.mpr ⟨by simp [segment], ?_⟩
    funext j
    change branch i j (x, y) = segment x y i.val (i.succAbove j)
    unfold branch segment
    split <;> split <;> first | rfl | omega
  rw [← hx, ← hy, ← ContinuousMultilinearMap.curryMid_apply,
    ← ContinuousMultilinearMap.curryMid_apply, ← _root_.sub_apply,
    ← map_sub, h, map_smul, _root_.smul_apply]
  rfl

theorem telescope (x y : E) (t : ℂ) (h : x - y = t • v) (m : ℕ) :
    p (m + 1) (fun _ => x) - p (m + 1) (fun _ => y) =
      t * quotient p v m (fun _ => (x, y)) := by
  let f (k : ℕ) := p (m + 1) (segment x y k)
  have hx : f (m + 1) = p (m + 1) (fun _ => x) := by
    exact congrArg _ (funext fun i => ite_eq_left i.isLt)
  have hy : f 0 = p (m + 1) (fun _ => y) := by
    exact congrArg _ (funext fun i => ite_eq_right (Nat.not_lt_zero i.val))
  rw [← hx, ← hy, ← sum_range_sub, ← Fin.sum_univ_eq_sum_range, quotient,
    _root_.sum_apply, mul_sum]
  exact sum_congr rfl fun i _ => step p v x y t h i

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
