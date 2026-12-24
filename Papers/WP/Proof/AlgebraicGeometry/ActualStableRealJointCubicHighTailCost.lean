import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailScale

/-! Cost of all transverse terms with fixed slow curvature and one slow derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut

open Physical Physical.Weak

private theorem high_radius_cost {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (q j : ℕ) :
    highRadius q s ^ 2 ≤ (s ^ 2 / 2) ^ (q - j) * s ^ 2 := by
  obtain ⟨hp,hu,_⟩ := high_radius_bounds q hs hs'
  have ht : s ^ 2 / 2 ≤ 1 := by nlinarith
  have he : highRadius q s ≤ (s ^ 2 / 2) ^ (q - j) :=
    pow_le_pow_of_le_one (by positivity) ht (by omega : q - j ≤ q + 1)
  rw [sq (highRadius q s)]
  exact mul_le_mul he (hu.trans (half_le_self (sq_nonneg _))) hp.le (by positivity)

theorem high_bend_cost (d p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s x m B : ℝ, ∀ f : ℕ → ℝ, 0 < s → s ≤ 1 → 0 ≤ B →
      (∀ j, ‖f j‖ ≤ highRadius q s ^ 2 * (tailFactor d (p + 1) j * B)) →
      ‖∑ j ∈ Finset.range (q + 1), orderWeight j *
        (iteratedDeriv (q - j) (rise (s ^ 2)) x * (deriv (rise s) m * f j))‖ ≤
      s * (M * B) := by
  choose A hA ha using fun j : ℕ => high_rise_cost (q - j)
  obtain ⟨D,hD,hd⟩ := slow_profile 1 (by decide)
  let c j := ‖orderWeight j‖ * (A j * D * tailFactor d (p + 1) j)
  have hc j : 0 ≤ c j := mul_nonneg (norm_nonneg _) (mul_nonneg
    (mul_nonneg (hA j) hD) (tailFactor_nonneg _ _ _))
  refine ⟨∑ j ∈ Finset.range (q + 1), c j, Finset.sum_nonneg fun j _ => hc j,?_⟩
  intro s x m B f hs hs' hB hf
  have hm : ‖deriv (rise s) m‖ * s ≤ D := by
    simpa only [iteratedDeriv_one] using hd s m hs hs'
  rw [Finset.sum_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  let a := iteratedDeriv (q - j) (rise (s ^ 2)) x
  let b := deriv (rise s) m
  let w := ‖orderWeight j‖
  let t := tailFactor d (p + 1) j
  have ht : 0 ≤ t := tailFactor_nonneg _ _ _
  have hw : 0 ≤ w := norm_nonneg _
  have ha' : ‖a‖ * (s ^ 2 / 2) ^ (q - j) ≤ A j := ha j _ _ (sq_pos_of_pos hs)
  have ha₀ := hA j
  have hb' : ‖b‖ * s ≤ D := hm
  have hf' := (hf j).trans (mul_le_mul_of_nonneg_right (high_radius_cost hs hs' q j)
    (mul_nonneg ht hB))
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ w * (‖a‖ * (‖b‖ * ((s ^ 2 / 2) ^ (q - j) * s ^ 2 * (t * B)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)) (norm_nonneg _)) hw
    _ = s * (w * ((‖a‖ * (s ^ 2 / 2) ^ (q - j)) * (‖b‖ * s) * t) * B) := by ring
    _ ≤ s * (w * (A j * D * t) * B) := by gcongr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut
