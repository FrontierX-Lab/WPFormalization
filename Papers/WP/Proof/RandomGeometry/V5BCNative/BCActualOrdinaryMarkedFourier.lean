import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCycleMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerPairBridgeFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringCharacteristic

/-! Fourier inversion of the original marked Budd–Curien bridge at the
actual displacement `-1` and the original red-leaf total. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

/-- The two integer displacements of one actual marked vertex. -/
def actualBCMarkedOffspringStep (m : ℕ × ℕ) : ℤ × ℤ := ((m.1 : ℤ) - 1, (m.2 : ℤ))

/-- The characteristic function of the original joint offspring and leaf
increment law. -/
def actualBCMarkedOffspringCharacteristic (t : ℝ × ℝ) : ℂ :=
  integerPairBridgeCharacteristic actualBCMarkedOffspring actualBCMarkedOffspringStep t

/-- The first marginal is the same original integer offspring increment law
used in the ordinary unmarked first-passage identity. -/
theorem actualBCMarkedOffspring_map_increment :
    actualBCMarkedOffspring.map (fun m => (actualBCMarkedOffspringStep m).1) =
      actualBCOffspringIncrement := by
  let step (m : ℕ × ℕ) : ℤ := (actualBCMarkedOffspringStep m).1
  have hStep : Measurable step := measurable_of_countable _
  ext E hE
  change actualBCMarkedOffspring.map step E = _
  rw [Measure.map_apply hStep hE, actualBCMarkedOffspring,
    Measure.sum_apply _ (hStep hE), actualBCOffspringIncrement_eq_weighted_atoms,
    Measure.sum_apply _ hE]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro k
  have hDir (e : ℕ) : Measure.dirac (k, e) (step ⁻¹' E) =
      Measure.dirac ((k : ℤ) - 1) E := by
    rw [Measure.dirac_apply' _ (hStep hE), Measure.dirac_apply' _ hE]
    rfl
  simp_rw [hDir]
  rw [ENNReal.tsum_mul_right, ordinaryMarkedOffspringWeight_arity_marginal]

/-- The exact two-dimensional Fourier coefficient gives the original
angular-tree joint mass of traversal length and physical leaf count. -/
theorem actualBCMarkedOffspring_leaf_bridge_fourier {n : ℕ} [NeZero n] (leaves : ℕ) :
    (∫ t, (actualBCMarkedOffspringCharacteristic t) ^ n *
        integerPairBridgePhase (1, -(leaves : ℤ)) t
      ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow)) =
      ((n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves}) •
          ((2 * Real.pi : ℂ) ^ 2) := by
  let ν := Measure.pi fun _ : Fin n => actualBCMarkedOffspring
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hEvent : {x : Fin n → ℕ × ℕ | ∑ i, actualBCMarkedOffspringStep (x i) = (-1, (leaves : ℤ))} =
      {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves} := by
    ext x
    change (∑ i, actualBCMarkedOffspringStep (x i)) = (-1, (leaves : ℤ)) ↔
      bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧ ∑ i, (x i).2 = leaves
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, bridgeWordWalk_length]
    change (∑ i, ordinaryMarkedIncrement x i) = -1 ∧
      (∑ i, ((x i).2 : ℤ)) = (leaves : ℤ) ↔ _
    rw [← Nat.cast_sum]
    simp only [Int.natCast_inj]
  have hMass := originalOrdinaryCriticalTree_length_leaf_mass_mul (n := n) leaves
  have hReal : ν.real {x | bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧
      ∑ i, (x i).2 = leaves} =
      (n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves} := by
    have h := congrArg ENNReal.toReal hMass
    simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      using h.symm
  have hFourier := integerPairBridge_probability_fourier (n := n) actualBCMarkedOffspring
    actualBCMarkedOffspringStep (-1, (leaves : ℤ))
  change _ = ν.real {x | ∑ i, actualBCMarkedOffspringStep (x i) = (-1, (leaves : ℤ))} •
    ((2 * Real.pi : ℂ) ^ 2) at hFourier
  rw [hEvent, hReal] at hFourier
  simpa only [actualBCMarkedOffspringCharacteristic, Prod.neg_mk, neg_neg] using hFourier

end WP.V5.Brownian.BC.OrdinaryOffspring
