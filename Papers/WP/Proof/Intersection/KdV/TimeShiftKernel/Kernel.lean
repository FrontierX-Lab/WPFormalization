import Papers.WP.Proof.Intersection.FullString
import Mathlib.Data.Finsupp.Weight

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Positive time weight: the variable with index `i` has weight `i+1`. -/
def timeWeight : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight (fun i : ℕ => i+1)

@[simp] theorem timeWeight_add (d e : ℕ →₀ ℕ) :
    timeWeight (d+e) = timeWeight d + timeWeight e := map_add _ _ _

@[simp] theorem timeWeight_single (i k : ℕ) :
    timeWeight (Finsupp.single i k) = k*(i+1) := by
  simp only [timeWeight, Finsupp.weight_single, smul_eq_mul]

/-- The homogeneous weight slice of an arbitrary multivariate formal series.
There is no finite-variable or finite-support assumption on `f`. -/
def timeWeightSlice (n : ℕ) (f : TimeSeries) : TimeSeries := fun d =>
  if timeWeight d = n then MvPowerSeries.coeff d f else 0

@[simp] theorem coeff_timeWeightSlice (n : ℕ) (f : TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (timeWeightSlice n f) =
      if timeWeight d = n then MvPowerSeries.coeff d f else 0 := rfl

/-- The actual coefficientwise finite time-shift operator. -/
def timeShift (f : TimeSeries) : TimeSeries :=
  shiftedTimes (fun i => MvPowerSeries.pderiv i f)

@[simp] theorem timeShift_zero : timeShift 0 = 0 := by
  apply MvPowerSeries.ext
  intro d
  simp [timeShift, coeff_shiftedTimes]

/-- Time shift raises positive weight by exactly one. -/
theorem timeShift_timeWeightSlice (n : ℕ) (f : TimeSeries) :
    timeShift (timeWeightSlice n f) = timeWeightSlice (n+1) (timeShift f) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_timeWeightSlice]
  change MvPowerSeries.coeff d (shiftedTimes _) = _
  rw [coeff_shiftedTimes]
  have hterm (k : ℕ) (hk : k ∈ d.support) :
      MvPowerSeries.coeff (d-Finsupp.single k 1)
        (if k=0 then 0 else MvPowerSeries.pderiv (k-1) (timeWeightSlice n f)) =
      if timeWeight d = n+1 then
        MvPowerSeries.coeff (d-Finsupp.single k 1)
          (if k=0 then 0 else MvPowerSeries.pderiv (k-1) f) else 0 := by
    cases k with
    | zero => simp
    | succ k =>
      have hw : timeWeight (d-Finsupp.single (k+1) 1) + ((k+1)+1) = timeWeight d :=
        Finsupp.weight_sub_single_add (Finsupp.mem_support_iff.mp hk)
      have hw' : timeWeight (d-Finsupp.single (k+1) 1+Finsupp.single k 1)+1 = timeWeight d := by
        rw [timeWeight_add, timeWeight_single, one_mul]
        omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        MvPowerSeries.coeff_pderiv, coeff_timeWeightSlice]
      by_cases hd : timeWeight d = n+1
      · have hn : timeWeight (d-Finsupp.single (k+1) 1+Finsupp.single k 1) = n := by omega
        simp only [ite_eq_left hn, ite_eq_left hd]
      · have hn : timeWeight (d-Finsupp.single (k+1) 1+Finsupp.single k 1) ≠ n := by omega
        simp only [ite_eq_right hn, ite_eq_right hd, zero_mul]
  calc
    _ = ∑ k ∈ d.support, if timeWeight d = n+1 then
        MvPowerSeries.coeff (d-Finsupp.single k 1)
          (if k=0 then 0 else MvPowerSeries.pderiv (k-1) f) else 0 :=
      Finset.sum_congr rfl hterm
    _ = _ := by
      by_cases hd : timeWeight d = n+1 <;> simp [hd, timeShift, coeff_shiftedTimes]

/-- Each slice has zero partial derivatives above its weight. This is a proved
property of the slice, not an assumption on the original infinite series. -/
theorem pderiv_timeWeightSlice_eq_zero (n i : ℕ) (hi : n ≤ i) (f : TimeSeries) :
    MvPowerSeries.pderiv i (timeWeightSlice n f) = 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_pderiv, coeff_timeWeightSlice]
  have hw : timeWeight (d+Finsupp.single i 1) ≠ n := by
    rw [timeWeight_add, timeWeight_single, one_mul]
    omega
  simp only [ite_eq_right hw, zero_mul, map_zero]

/-- Formal partial derivatives commute on all infinite-variable series. -/
theorem timeSeries_pderiv_comm (f : TimeSeries) (i j : ℕ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  apply MvPowerSeries.ext
  intro d
  simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst j; rfl
  · have hidx : d+Finsupp.single i 1+Finsupp.single j 1 =
        d+Finsupp.single j 1+Finsupp.single i 1 := by abel
    rw [hidx]
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    ring

/-- Exact commutator of a partial derivative with the actual time shift. -/
theorem pderiv_timeShift (f : TimeSeries) (i : ℕ) :
    MvPowerSeries.pderiv (i+1) (timeShift f) =
      MvPowerSeries.pderiv i f + timeShift (MvPowerSeries.pderiv (i+1) f) := by
  rw [timeShift, pderiv_shiftedTimes]
  simp only [shiftedEntry, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  congr 1
  apply congrArg shiftedTimes
  funext j
  exact timeSeries_pderiv_comm f (i+1) j

/-- On a fixed weight slice, zero time shift forces every partial to vanish. -/
theorem pderiv_slice_eq_zero_of_timeShift_eq_zero (f : TimeSeries)
    (hf : timeShift f = 0) (n i : ℕ) :
    MvPowerSeries.pderiv i (timeWeightSlice n f) = 0 := by
  have hT : timeShift (timeWeightSlice n f) = 0 := by
    rw [timeShift_timeWeightSlice, hf]
    apply MvPowerSeries.ext
    intro d
    simp only [coeff_timeWeightSlice, map_zero, ite_self]
  have hstep (j : ℕ) (hj : MvPowerSeries.pderiv (j+1) (timeWeightSlice n f) = 0) :
      MvPowerSeries.pderiv j (timeWeightSlice n f) = 0 := by
    have h := pderiv_timeShift (timeWeightSlice n f) j
    simpa only [hT, hj, map_zero, timeShift_zero, add_zero] using h.symm
  have hdown (k j : ℕ) (hj : MvPowerSeries.pderiv (j+k) (timeWeightSlice n f) = 0) :
      MvPowerSeries.pderiv j (timeWeightSlice n f) = 0 := by
    induction k generalizing j with
    | zero => simpa using hj
    | succ k ih =>
      apply hstep
      apply ih (j+1)
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj
  exact hdown n i (pderiv_timeWeightSlice_eq_zero n (i+n) (by omega) f)

/-- The kernel of the genuine infinite-variable time shift consists of constants. -/
theorem eq_constant_of_timeShift_eq_zero (f : TimeSeries) (hf : timeShift f = 0) :
    f = MvPowerSeries.C (MvPowerSeries.coeff 0 f) := by
  have hs (n : ℕ) : timeWeightSlice n f =
      MvPowerSeries.C (MvPowerSeries.coeff 0 (timeWeightSlice n f)) := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      rw [pderiv_slice_eq_zero_of_timeShift_eq_zero f hf, MvPowerSeries.pderiv_C]
    · simp only [MvPowerSeries.constantCoeff_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]
  · have h := congrArg (MvPowerSeries.coeff d) (hs (timeWeight d))
    simpa only [coeff_timeWeightSlice, ↓reduceIte, MvPowerSeries.coeff_C, ite_eq_right hd] using h

/-- A constant value of the time shift must be zero, hence the input is constant. -/
theorem timeShift_eq_constant_iff (f : TimeSeries) (c : ℚ) :
    timeShift f = MvPowerSeries.C c ↔ c = 0 ∧ f = MvPowerSeries.C (MvPowerSeries.coeff 0 f) := by
  constructor
  · intro h
    have hc := congrArg (MvPowerSeries.coeff 0) h
    have hz : MvPowerSeries.coeff 0 (timeShift f) = 0 := coeff_zero_shiftedTimes _
    rw [hz] at hc
    have hc0 : c = 0 := by simpa using hc.symm
    refine ⟨hc0, eq_constant_of_timeShift_eq_zero f ?_⟩
    simpa only [hc0, map_zero] using h
  · rintro ⟨rfl, hf⟩
    rw [hf, map_zero]
    apply MvPowerSeries.ext
    intro d
    simp [timeShift, coeff_shiftedTimes, MvPowerSeries.pderiv_C]

end WP.Analysis.DifferentialPolynomials
