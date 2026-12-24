import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSplitSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Convert the full measured recurrence to finite sums with no analytic remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def finiteStep (g : ℕ) (x : ℝ) (L : List ℝ) :=
  (∑ j : Fin L.length, L.get j * edgeSum g x (L.get j) (L.eraseIdx j.val)) +
    (1 / 2 * (if g = 0 then 0 else handleSum (g-1) x L) +
      1 / 2 * ∑ k ∈ Finset.range (g+1), ∑ I ∈ (Finset.range L.length).powerset,
        pairSum k (g-k) x (choose (fun i => decide (i ∈ I)) L)
          (choose (fun i => !decide (i ∈ I)) L))

theorem step_finite (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) :
    L.prod * step paired g x L = finiteStep g x L := by
  rw [step,finiteStep,mul_add,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => edge_eq g hx L j
  rw [mul_add,mul_left_comm L.prod,handle_eq g hx,mul_left_comm L.prod,Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => separated_eq g k _ hx L

def FiniteLaw : Prop :=
  ∀ g x (L : List ℝ), 2 ≤ WP.complexity g (L.length + 1) → 0 < x → (∀ t ∈ L, 0 < t) →
    lifted g (x :: L) = x * finiteStep g x L

theorem step_iff (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ)
    (hc : 2 ≤ WP.complexity g (L.length + 1)) (hL : ∀ t ∈ L, 0 < t) :
    paired g (x :: L) = step paired g x L ↔ lifted g (x :: L) = x * finiteStep g x L := by
  have hs : WP.Stable g (x :: L).length := by
    unfold WP.Stable
    unfold WP.complexity at hc
    rw [List.length_cons]
    omega
  have hp : 0 < L.prod := List.prod_pos hL
  rw [lifted,stable,ite_eq_left hs,List.prod_cons,← step_finite g hx,mul_assoc]
  rw [mul_right_inj' hx.ne',mul_right_inj' hp.ne']

theorem finite_iff : Law paired ↔ FiniteLaw := by
  constructor
  · exact fun h g x L hc hx hp => (step_iff g hx L hc hp).mp (h g x L hc hx hp)
  · exact fun h g x L hc hx hp => (step_iff g hx L hc hp).mpr (h g x L hc hx hp)

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
