import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryLeafGaussianSum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLeafProportion

/-! A tight tail at the square-root scale for the true red-leaf residual. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

/-- The actual joint endpoint residual evaluated on the original angular child. -/
def originalOrdinaryMarkedScaledRedResidual (t : FiniteTree) : ℝ :=
  ordinaryMarkedLeafResidual (ordinaryMarkedWordReadout t).length t.1.numLeaves /
    Real.sqrt ((ordinaryMarkedWordReadout t).length : ℝ)

theorem measurable_originalOrdinaryMarkedScaledRedResidual :
    Measurable originalOrdinaryMarkedScaledRedResidual := by
  let N (t : FiniteTree) := (ordinaryMarkedWordReadout t).length
  let L (t : FiniteTree) := t.1.numLeaves
  have hN : Measurable N := (measurable_of_countable List.length).comp
    measurable_ordinaryMarkedWordReadout
  have hL : Measurable L := measurable_nonrootLeaves
  change Measurable (fun t => ordinaryMarkedLeafResidual (N t) (L t) / Real.sqrt (N t : ℝ))
  exact ((measurable_of_countable
    (fun p : ℕ × ℕ => ordinaryMarkedLeafResidual p.1 p.2)).comp (hN.prodMk hL)).div
      (Real.continuous_sqrt.measurable.comp ((measurable_of_countable
        (fun n : ℕ => (n : ℝ))).comp hN))

private theorem redResidual_squared_eq (n leaves : ℕ) :
    (ordinaryMarkedLeafResidual n leaves / Real.sqrt (n : ℝ))^2 =
      (ordinaryMarkedLeafResidual n leaves)^2 / (n : ℝ) := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem leafExponent_bound (n leaves : ℕ) (hN : 0 < n) (hL : 0 < leaves)
    (μ K B : ℝ) (hμ : 0 < μ) (hK : 0 < K) (hB : 0 ≤ B)
    (hSize : (n : ℝ) ≤ K * (leaves : ℝ))
    (hTail : B ≤ |((leaves : ℝ) - (n : ℝ) * μ) / Real.sqrt (n : ℝ)|) :
    Real.exp (-((leaves : ℝ) - (n : ℝ) * μ)^2 / (2 * (n : ℝ))) ≤
      Real.exp (-(B^2) / 4) *
        Real.exp (-(μ^2 / (4*K)) * (((n : ℝ) - (leaves : ℝ) / μ) /
          Real.sqrt (leaves : ℝ))^2) := by
  let r := (leaves : ℝ) - (n : ℝ) * μ
  let x := (n : ℝ) - (leaves : ℝ) / μ
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hN
  have hl : (0 : ℝ) < leaves := Nat.cast_pos.2 hL
  have hSquare := (sq_le_sq₀ hB (abs_nonneg _)).2 hTail
  change B^2 ≤ |r / Real.sqrt (n : ℝ)|^2 at hSquare
  rw [sq_abs, div_pow, Real.sq_sqrt hn.le] at hSquare
  have hr : r = -μ * x := by
    dsimp [r, x]
    field_simp [hμ.ne']
    ring
  have hx : μ^2 / (4*K) * (x / Real.sqrt (leaves : ℝ))^2 ≤ r^2 / (4 * (n : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hl.le, hr, mul_pow, neg_sq]
    calc
      _ = μ^2 * x^2 / (4 * (K * (leaves : ℝ))) := by
        field_simp [hK.ne', hl.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hSize (by norm_num))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -r^2 / (2 * (n : ℝ)) ≤
    -B^2 / 4 + -(μ^2 / (4*K)) * (x / Real.sqrt (leaves : ℝ))^2
  have hHalf : -r^2 / (2 * (n : ℝ)) =
      -(r^2 / (4 * (n : ℝ))) - r^2 / (4 * (n : ℝ)) := by
    field_simp [hn.ne']
    ring
  rw [hHalf, neg_mul]
  have hSquare' : B^2 / 4 ≤ r^2 / (4 * (n : ℝ)) := by
    calc
      _ ≤ (r^2 / (n : ℝ)) / 4 := div_le_div_of_nonneg_right hSquare (by norm_num)
      _ = _ := by ring
  nlinarith only [hx, hSquare']

/-- The fixed-leaf unconditioned mass in the true square-root residual tail
is Gaussian in the cutoff, on the original linear range of lengths. -/
theorem originalOrdinaryMarked_leafResidual_linearBand_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ leaves : ℕ, 2 ≤ leaves → ∀ B : ℝ, 0 ≤ B →
      criticalTreeMeasure (Real.pi / 2)
        {t | t.1.numLeaves = leaves ∧
          ((ordinaryMarkedWordReadout t).length : ℝ) ≤
            (2 / actualBCMarkedRedMean) * (leaves : ℝ) ∧
          B ≤ |originalOrdinaryMarkedScaledRedResidual t|} ≤
      ENNReal.ofReal (C * Real.exp (-B^2 / 4) * Real.sqrt (leaves : ℝ) / (leaves : ℝ)^2) := by
  obtain ⟨A, hA, hEnv⟩ := originalOrdinaryMarked_length_leaves_gaussian_envelope
  let μ := actualBCMarkedRedMean
  have hμ : 0 < μ := actualBCMarkedRedMean_mem_unit.1
  let K := 2 / μ
  have hK : 0 < K := by dsimp [K]; positivity
  let c := μ^2 / (4*K)
  have hc : 0 < c := by dsimp [c]; positivity
  let C := A * (2 * Real.exp (2*c) * (1+c⁻¹))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun leaves hLeaves B hB => ?_⟩
  let ν := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure ν :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let m : ℝ := leaves
  have hm : 0 < m := Nat.cast_pos.2 (by omega)
  have hs : 1 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) hm.le]
    have hm₂ : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hLeaves
    norm_num
    linarith
  let S (n : ℕ) : Set FiniteTree :=
    {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves}
  let good (n : ℕ) : Prop := (n : ℝ) ≤ K*m ∧
      B ≤ |ordinaryMarkedLeafResidual n leaves / Real.sqrt (n : ℝ)|
  let E (n : ℕ) := if good n then S n else ∅
  let D := {t : FiniteTree | t.1.numLeaves = leaves ∧
    ((ordinaryMarkedWordReadout t).length : ℝ) ≤ K*m ∧
    B ≤ |originalOrdinaryMarkedScaledRedResidual t|}
  have hCover : D ⊆ ⋃ n, E n := by
    intro t ht
    refine mem_iUnion.mpr ⟨(ordinaryMarkedWordReadout t).length, ?_⟩
    have hg : good (ordinaryMarkedWordReadout t).length := by
      refine ⟨ht.2.1, ?_⟩
      simpa only [originalOrdinaryMarkedScaledRedResidual, ht.1] using ht.2.2
    rw [show E (ordinaryMarkedWordReadout t).length = S _ from ite_eq_left hg]
    exact ⟨rfl, ht.1⟩
  let β := A * Real.exp (-B^2 / 4) / m^2
  let f (n : ℕ) := Real.exp (-c * (((n : ℝ) - m / μ) / Real.sqrt m)^2)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hAtom (n : ℕ) : ν (E n) ≤ ENNReal.ofReal β * ENNReal.ofReal (f n) := by
    by_cases hg : good n
    · rw [show E n = S n from ite_eq_left hg]
      by_cases hn : leaves ≤ n
      · have hn₂ : 2 ≤ n := hLeaves.trans hn
        have hmN : m ≤ (n : ℝ) := by dsimp [m]; exact_mod_cast hn
        have hSq : m^2 ≤ (n : ℝ)^2 := (sq_le_sq₀ hm.le (Nat.cast_nonneg n)).2 hmN
        have h0 := hEnv n hn₂ leaves
        have hExp := leafExponent_bound n leaves (by omega) (by omega) μ K B hμ hK hB hg.1 hg.2
        have hMass : m^2 * (ν (S n)).toReal ≤ A * Real.exp (-B^2 / 4) * f n :=
          (mul_le_mul_of_nonneg_right hSq ENNReal.toReal_nonneg).trans
            (h0.trans ((mul_le_mul_of_nonneg_left hExp hA).trans_eq (mul_assoc _ _ _).symm))
        rw [← ENNReal.ofReal_mul hβ]
        apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (mul_nonneg hβ (Real.exp_pos _).le)).2
        rw [show β * f n = (A * Real.exp (-B^2 / 4) * f n) / m^2 by dsimp [β]; ring]
        exact (le_div_iff₀ (sq_pos_of_pos hm)).2 (by simpa only [mul_comm] using hMass)
      · rw [show ν (S n) = 0 from originalOrdinaryMarked_length_leaves_zero_of_lt (lt_of_not_ge hn)]
        exact zero_le
    · rw [show E n = ∅ from ite_eq_right hg, measure_empty]
      exact zero_le
  change ν D ≤ _
  calc
    ν D ≤ ∑' n : ℕ, ν (E n) := (measure_mono hCover).trans (measure_iUnion_le _)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal β * ENNReal.ofReal (f n) :=
      ENNReal.tsum_le_tsum hAtom
    _ ≤ ENNReal.ofReal β *
        ENNReal.ofReal (2 * Real.exp (2*c) * (1+c⁻¹) * Real.sqrt m) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact actualOrdinary_shiftedGaussian_tsum_le c hc (m / μ) (Real.sqrt m) hs
    _ = _ := by
      rw [← ENNReal.ofReal_mul hβ]
      congr 1
      dsimp [β, C, m]
      ring

end WP.V5.Brownian.BC.OrdinaryOffspring
