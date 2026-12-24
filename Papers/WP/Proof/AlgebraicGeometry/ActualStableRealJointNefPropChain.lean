import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropAdvance

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable {U D : ℕ → ℝ} {m d A : ℕ}

theorem chain (hd : KernelBounds D) (ha : A ≤ d)
    (hp : ∀ j, j ≤ A → 0 < U j) (hu : MonotoneOn U (Set.Iic A))
    (he : ∀ j, 1 ≤ j → j ≤ A → SmallError U D d j)
    (hm : 1 ≤ m) (ht : m ≤ A) : Chain U m := by
  induction m,hm using Nat.le_induction with
  | base => exact chain_one
  | succ i hi ih =>
    have hj : i ≤ A := by omega
    have hh := ih hj
    exact extension hh (hp _ (by omega))
      (hu (show i - 1 ≤ A by omega) hj (by omega)) (advance hd ha hi ht hp hu he hh)

theorem propagation (hd : KernelBounds D) (ha : A ≤ d)
    (hp : ∀ j, j ≤ A → 0 < U j) (hu : MonotoneOn U (Set.Iic A))
    (he : ∀ j, 1 ≤ j → j ≤ A → SmallError U D d j)
    (hm : 1 ≤ m) (ht : m < A) :
    0 ≤ slope U (m + 1) - slope U m ∧
      slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15 :=
  advance hd ha hm ht hp hu he (chain hd ha hp hu he hm ht.le)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
