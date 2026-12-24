import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMatrix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNShear

/-! The standard exterior tensor pairs adjacent real coordinates in their given order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

open ComplexEtale.Collision
variable {d e : ℕ}

open FibrePatch Matrix

def even (i : Fin d) : Fin (2 * d) := ⟨2 * i.val, by omega⟩
def odd (i : Fin d) : Fin (2 * d) := ⟨2 * i.val + 1, by omega⟩

def interleave (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) where
  toFun := Sum.elim even odd
  invFun i := if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
    else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv i := by
    cases i with
    | inl i =>
      simp only [Sum.elim_inl, even, show 2 * i.val % 2 = 0 by omega, ite_true, Sum.inl.injEq]
      exact Fin.ext (by simp only; omega)
    | inr i =>
      simp only [Sum.elim_inr, odd, show (2 * i.val + 1) % 2 ≠ 0 by omega, ite_false,
        Sum.inr.injEq]
      exact Fin.ext (by simp only; omega)
  right_inv i := by
    dsimp only
    split <;> apply Fin.ext <;> simp only [Sum.elim_inl, Sum.elim_inr, even, odd] <;> omega

theorem standard_eval (d : ℕ) (x y : RealModel d) :
    standard d ![x,y] =
      ∑ i : Fin d, (x (even i) * y (odd i) - x (odd i) * y (even i)) := by
  induction d with
  | zero => simp [standard]
  | succ d ih =>
    let h : d + 1 = d + 1 := rfl
    let p := FibrePatch.projection h
    let q := fibreProjection h
    have hp : p ∘ ![x,y] = ![p x,p y] := by funext i; fin_cases i <;> rfl
    have hq : (Pi.basisFun ℝ (Fin 2)).det (q ∘ ![x,y]) =
        x (even (Fin.last d)) * y (odd (Fin.last d)) -
          x (odd (Fin.last d)) * y (even (Fin.last d)) := by
      rw [Pi.basisFun_det_apply, det_fin_two]
      rfl
    rw [standard,Fin.sum_univ_castSucc]
    change standard d (p ∘ ![x,y]) + (Pi.basisFun ℝ (Fin 2)).det (q ∘ ![x,y]) = _
    rw [hp,hq,ih]
    rfl

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
