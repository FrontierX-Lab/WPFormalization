import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeAgreement

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
theorem lattice_selected {I Y' : Type} [Finite I] [DecidableEq I] {b : (I → ℝ) → Y'}
    {k : ℝ} (S : List I) (hp : ∀ j ∈ S, ∀ v, b (waistShift j k v) = b v)
    (v : I → ℝ) (z : I → ℤ) (hz : ∀ i ∉ S, z i = 0) :
     b (v + fun i => k * (z i : ℝ)) = b v := by
  let _ := Fintype.ofFinite I
  have ht (j : I) (u : I → ℝ) : b (waistShift j (k * z j) u) = b u := by
    by_cases hj : j ∈ S
    swap
    · simp [hz j hj, waistShift]
    have hh : Periodic (fun t => b (waistShift j t u)) k := by
      intro t
      dsimp only
      rw [add_comm t, ← waistShift_sum, hp j hj]
    have h := hh.zsmul (z j) 0
    simpa [waistShift, mul_comm] using h
  have he (T : Finset I) : b (v + ∑ j ∈ T, Pi.single j (k * (z j : ℝ))) = b v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j _), ← add_assoc]
      exact (ht j _).trans ih
  have h : (∑ j : I, Pi.single j (k * (z j : ℝ))) = fun j => k * (z j : ℝ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Pi.single_eq_of_ne (Ne.symm hji) _
    simp
  exact h ▸ he Finset.univ


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
