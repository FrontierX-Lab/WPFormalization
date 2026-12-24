import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeOffCenter

/-! The original angular joint point masses have a summable Gaussian envelope. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

/-- Uniform Gaussian leaf decay with the two-dimensional bridge point
factor, using the two middle blocks of the original word. -/
theorem actualMarkedBridge_pointMass_gaussian_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ × ℤ,
      (n : ℝ) * actualMarkedBridgePointMass n z ≤ C * Real.exp
        (-((z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean)^2 / (2 * (n : ℝ))) := by
  obtain ⟨C, hC, hSplit⟩ := actualMarkedBridge_pointMass_offcenter_split
  refine ⟨12 * C, by positivity, fun n hn z => ?_⟩
  let m := n / 2
  let k := n - m
  have hm : 0 < m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k, m]; omega
  have hSum : m + k = n := by dsimp [k, m]; omega
  have hmN : m ≤ n := by dsimp [m]; omega
  have hkN : k ≤ n := by dsimp [k, m]; omega
  have hmC : n ≤ 3 * m := by dsimp [m]; omega
  have hkC : n ≤ 3 * k := by dsimp [k, m]; omega
  let r := (z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean
  let d := |r| / 2
  let G := Real.exp (-r^2 / (2 * (n : ℝ)))
  have hSp := hSplit m k hm hk z
  dsimp only at hSp
  rw [hSum] at hSp
  change actualMarkedBridgePointMass n z ≤
    (C / (k : ℝ)) * (2 * Real.exp (-2 * d^2 / (m : ℝ))) +
      (C / (m : ℝ)) * (2 * Real.exp (-2 * d^2 / (k : ℝ))) at hSp
  have hExp (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
      Real.exp (-2 * d^2 / (j : ℝ)) ≤ G := by
    apply Real.exp_le_exp.mpr
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hJN : (2 : ℝ) * (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hjn
    have h := div_le_div_of_nonneg_left (sq_nonneg r)
      (show 0 < (2 : ℝ) * (j : ℝ) by positivity) hJN
    have hEq : -2 * d^2 / (j : ℝ) = -(r^2 / (2 * (j : ℝ))) := by
      dsimp [d]
      rw [div_pow, sq_abs]
      ring
    rw [hEq]
    exact (neg_le_neg h).trans_eq (neg_div _ _).symm
  have hCoeff (j : ℕ) (hj : 0 < j) (hjn : n ≤ 3 * j) :
      (n : ℝ) * (C / (j : ℝ)) ≤ 3 * C := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hJN : (n : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hjn
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hj').2 <| by
      have h := mul_le_mul_of_nonneg_right hJN hC
      linarith
  calc
    (n : ℝ) * actualMarkedBridgePointMass n z ≤
        (n : ℝ) * ((C / (k : ℝ)) * (2 * Real.exp (-2 * d^2 / (m : ℝ))) +
          (C / (m : ℝ)) * (2 * Real.exp (-2 * d^2 / (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hSp (Nat.cast_nonneg _)
    _ = ((n : ℝ) * (C / (k : ℝ))) * (2 * Real.exp (-2 * d^2 / (m : ℝ))) +
          ((n : ℝ) * (C / (m : ℝ))) * (2 * Real.exp (-2 * d^2 / (k : ℝ))) := by ring
    _ ≤ (3 * C) * (2 * G) + (3 * C) * (2 * G) := by
      apply add_le_add
      · exact mul_le_mul (hCoeff k hk hkC)
          (mul_le_mul_of_nonneg_left (hExp m hm hmN) (by positivity))
          (by positivity) (by positivity)
      · exact mul_le_mul (hCoeff m hm hmC)
          (mul_le_mul_of_nonneg_left (hExp k hk hkN) (by positivity))
          (by positivity) (by positivity)
    _ = (12 * C) * G := by ring

/-- The original angular tree joint point mass satisfies a uniform
two-dimensional Gaussian envelope in the true physical leaf deviation. -/
theorem originalOrdinaryMarked_length_leaves_gaussian_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ leaves : ℕ,
      (n : ℝ)^2 * (criticalTreeMeasure (Real.pi / 2)).real
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} ≤
          C * Real.exp (-(ordinaryMarkedLeafResidual n leaves)^2 / (2 * (n : ℝ))) := by
  obtain ⟨C, hC, hEnv⟩ := actualMarkedBridge_pointMass_gaussian_envelope
  refine ⟨C, hC, fun n hn leaves => ?_⟩
  let : NeZero n := ⟨by omega⟩
  have hE : {x : Fin n → ℕ × ℕ | actualMarkedWordSum x = (-1, (leaves : ℤ))} =
      {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves} := by
    ext x
    change (∑ i, actualBCMarkedOffspringStep (x i)) = (-1, (leaves : ℤ)) ↔
      bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, bridgeWordWalk_length]
    change (∑ i, ordinaryMarkedIncrement x i) = -1 ∧
      (∑ i, ((x i).2 : ℤ)) = (leaves : ℤ) ↔ _
    rw [← Nat.cast_sum]
    simp only [Int.natCast_inj]
  have hMass := congrArg ENNReal.toReal
    (originalOrdinaryCriticalTree_length_leaf_mass_mul (n := n) leaves)
  rw [← hE] at hMass
  have hReal : (n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} =
        actualMarkedBridgePointMass n (-1, (leaves : ℤ)) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def,
      actualMarkedBridgePointMass] using hMass
  rw [pow_two, mul_assoc, hReal]
  simpa only [ordinaryMarkedLeafResidual, Int.cast_natCast] using
    hEnv n hn (-1, (leaves : ℤ))

end WP.V5.Brownian.BC.OrdinaryOffspring
