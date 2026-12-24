import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropSeries

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

variable {U D : ℕ → ℝ} {m d : ℕ}

def KernelBounds (D : ℕ → ℝ) :=
  (∀ j, 0 ≤ D j) ∧ 1.34 * (Real.pi ^ 2 / 15) ≤ D 1 ∧
    ∀ n, ∑ j ∈ Finset.range (n + 1), (j : ℝ) * D j ≤ 1.09

def SmallError (U D : ℕ → ℝ) (d m : ℕ) :=
  error U D (Real.pi ^ 2 / 30) d m ∈
    Set.Icc (-0.10 * (Real.pi ^ 2 / 15)) (0.24 * (Real.pi ^ 2 / 15))

theorem increment (hm : m < d) (hd : KernelBounds D)
    (h : SmallError U D d m) (h' : SmallError U D d (m + 1))
    (hs : D 1 ≤ series U D (m + 1) - series U D m)
    (ht : series U D (m + 1) - series U D m ≤ 1.09) :
    0 ≤ slope U (m + 1) - slope U m ∧
      slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15 := by
  have he : ((d - m : ℕ) : ℝ) = ((d - (m + 1) : ℕ) : ℝ) + 1 :=
    by exact_mod_cast (show d - m = d - (m + 1) + 1 by omega)
  obtain ⟨ha,hb⟩ := h
  obtain ⟨hc,he'⟩ := h'
  unfold error at ha hb hc he'
  rw [he] at ha hb
  have hp : 1.09 ≤ 1.66 * (Real.pi ^ 2 / 15) := by nlinarith [Real.pi_gt_d4]
  constructor
  · linarith only [hd.2.1,hb,hc,hs]
  linarith only [ha,he',ht,hp]

theorem ratio_step
    (hp : 0 < U (m - 1)) (hu : U (m - 1) ≤ U m)
    (hs : slope U (m + 1) - slope U m ≤ Real.pi ^ 2 / 15) :
    ratio U (m + 1) ≤ ratio U m := by
  have ht : 1 ≤ ratio U m := (one_le_div hp).mpr hu
  have he (i : ℕ) : slope U i = (i : ℝ) * ratio U i := mul_div_assoc _ _ _
  rw [he,he,Nat.cast_add,Nat.cast_one] at hs
  have hp' : Real.pi ^ 2 / 15 ≤ 1 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 1 by positivity)
  linarith only [ht,hs,hp']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
