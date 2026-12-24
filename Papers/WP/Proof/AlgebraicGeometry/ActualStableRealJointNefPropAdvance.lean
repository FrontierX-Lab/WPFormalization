import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropIncrement

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable {U D : ℕ → ℝ} {m d A : ℕ}

def Chain (U : ℕ → ℝ) (m : ℕ) :=
  ∀ i, 1 ≤ i → i ≤ m → slope U i ≤ slope U m ∧ ratio U m ≤ ratio U i

theorem chain_one : Chain U 1 := by
  intro i hi hj
  rw [le_antisymm hj hi]
  exact ⟨le_rfl,le_rfl⟩

theorem extension (h : Chain U m) (hp : 0 < U (m - 1)) (hu : U (m - 1) ≤ U m)
    (hs : 0 ≤ slope U (m + 1) - slope U m ∧
      slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15) :
    Chain U (m + 1) := by
  intro i hi hj
  rcases eq_or_lt_of_le hj with rfl|ht
  · exact ⟨le_rfl,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := h i hi (by omega)
  exact ⟨h₁.trans (sub_nonneg.mp hs.1),(ratio_step hp hu hs.2).trans h₂⟩

theorem advance (hd : KernelBounds D) (ha : A ≤ d) (hm : 1 ≤ m) (ht : m < A)
    (hp : ∀ j, j ≤ A → 0 < U j) (hu : MonotoneOn U (Set.Iic A))
    (he : ∀ j, 1 ≤ j → j ≤ A → SmallError U D d j) (h : Chain U m) :
    0 ≤ slope U (m + 1) - slope U m ∧
      slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15 := by
  have hm' := hp (m - 1) (by omega)
  have hs (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m) :
      0 ≤ shift U (m + 1) j - shift U m j ∧
        shift U (m + 1) j - shift U m j ≤ j := by
    obtain ⟨h₁,h₂⟩ := h (m - j + 1) (by omega) (by omega)
    exact step_bounds hj' hm' (hp m ht.le) (hp _ (by omega))
      (hu (show m - j ≤ A by omega) (show m - 1 ≤ A by omega) (by omega)) h₁ h₂
  exact increment (by omega) hd (he m hm ht.le) (he _ (by omega) ht)
    (lower_series hd.1 hm hm' (hp _ ht.le) fun j hl hr => (hs j hl hr).1)
    ((upper_series hd.1 hm fun j hl hr => (hs j hl hr).2).trans (hd.2.2 m))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
