import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityMoment

/-! Disjoint pairs of new and original labels, and their derivative orders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed
open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open WP.V5.Local WP.V5.Local.FN OpenSmoothChartArrows
open Collision (stable_succ)
open scoped _root_.Topology
attribute [local instance] finiteType

variable {g n m : ℕ} (hg : 3 ≤ g)

def manyPairs (e : Fin m ↪ Fin n) : Pairs (root hg (n + m)) m where
  toFun x := ⟨⟨if x.2 then m + (e x.1).val else x.1.val, by
    change _ < n + m
    split <;> omega⟩,rfl⟩
  inj' := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he := congrArg (fun z => z.val.val) h
    cases b <;> cases c
    · exact congrArg (fun z => (z,false)) (Fin.ext he)
    · change x.val = m + (e y).val at he
      omega
    · change m + (e x).val = y.val at he
      omega
    · change m + (e x).val = m + (e y).val at he
      exact congrArg (fun z => (z,true)) (e.injective (Fin.ext (Nat.add_left_cancel he)))

theorem many_fresh (e : Fin m ↪ Fin n) (j : Fin m) :
    (manyPairs hg e (j,false)).val = (⟨j.val,by omega⟩ : Fin (n + m)) := rfl

theorem many_old (e : Fin m ↪ Fin n) (j : Fin m) :
    (manyPairs hg e (j,true)).val = (⟨m + (e j).val,by omega⟩ : Fin (n + m)) := rfl

theorem many_axis_degrees (h : m ≤ n) (k : Fin m → ℕ) :
    List.ofFn (axisDegrees (Fin.castLEEmb h) k) =
      List.ofFn k ++ List.replicate (n - m) 0 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]
    omega
  intro i hi hj
  rw [List.getElem_ofFn]
  by_cases he : i < m
  · rw [List.getElem_append_left (by simpa using he),List.getElem_ofFn]
    exact (Fin.castLEEmb h).injective.extend_apply k 0 ⟨i,he⟩
  rw [List.getElem_append_right (by simpa using le_of_not_gt he),List.getElem_replicate]
  have hi' : i < n := by simpa only [List.length_ofFn] using hi
  have hx : ¬∃ j, Fin.castLEEmb h j = ⟨i,hi'⟩ := by
    rintro ⟨j,hj⟩
    have he' : j.val = i := congrArg Fin.val hj
    exact he (he' ▸ j.isLt)
  exact Function.extend_apply' k (fun _ : Fin n => (0 : ℕ)) ⟨i,hi'⟩ hx

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
