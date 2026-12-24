import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.VirasoroStatement
import Papers.WP.Proof.Intersection.KdVCombinatorics

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- Negative descendant labels act by zero, exactly as in the original psi interface. -/
def signedTimeDerivative (k : ℤ) : Derivation ℚ TimeSeries TimeSeries :=
  if 0 ≤ k then MvPowerSeries.pderiv k.toNat else 0

theorem signedTimeDerivative_of_nonneg (k : ℤ) (hk : 0 ≤ k) :
    signedTimeDerivative k = MvPowerSeries.pderiv k.toNat := by
  rw [signedTimeDerivative, ite_eq_left hk]

theorem signedTimeDerivative_of_neg (k : ℤ) (hk : k < 0) : signedTimeDerivative k = 0 := by
  rw [signedTimeDerivative, ite_eq_right (by omega)]

@[simp] theorem signedTimeDerivative_natCast (k : ℕ) :
    signedTimeDerivative (k : ℤ) = MvPowerSeries.pderiv k := by
  simp [signedTimeDerivative]

theorem signedTimeDerivative_commute (k l : ℤ) (f : TimeSeries) :
    signedTimeDerivative k (signedTimeDerivative l f) =
      signedTimeDerivative l (signedTimeDerivative k f) := by
  by_cases hk : 0 ≤ k
  · by_cases hl : 0 ≤ l
    · rw [signedTimeDerivative_of_nonneg k hk, signedTimeDerivative_of_nonneg l hl]
      exact timeSeries_pderiv_comm f _ _
    · rw [signedTimeDerivative_of_neg l (by omega)]
      simp
  · rw [signedTimeDerivative_of_neg k (by omega)]
    simp

/-- Iterated derivatives retain every label, including repeated equal descendants. -/
def listTimeDerivative : List ℤ → TimeSeries → TimeSeries
  | [], f => f
  | k :: L, f => signedTimeDerivative k (listTimeDerivative L f)

@[simp] theorem listTimeDerivative_nil (f : TimeSeries) : listTimeDerivative [] f = f := rfl
@[simp] theorem listTimeDerivative_cons (k : ℤ) (L : List ℤ) (f : TimeSeries) :
    listTimeDerivative (k::L) f = signedTimeDerivative k (listTimeDerivative L f) := rfl

theorem listTimeDerivative_commute (L : List ℤ) (k : ℤ) (f : TimeSeries) :
    listTimeDerivative L (signedTimeDerivative k f) =
      signedTimeDerivative k (listTimeDerivative L f) := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [listTimeDerivative_cons, ih, signedTimeDerivative_commute,
      listTimeDerivative_cons]

theorem listTimeDerivative_cons_right (k : ℤ) (L : List ℤ) (f : TimeSeries) :
    listTimeDerivative (k::L) f = listTimeDerivative L (signedTimeDerivative k f) :=
  (listTimeDerivative_commute L k f).symm

theorem listTimeDerivative_perm {L M : List ℤ} (h : L.Perm M) (f : TimeSeries) :
    listTimeDerivative L f = listTimeDerivative M f := by
  induction h with
  | nil => rfl
  | cons k h ih => rw [listTimeDerivative_cons, listTimeDerivative_cons, ih]
  | swap k l L =>
    simp only [listTimeDerivative_cons]
    exact signedTimeDerivative_commute _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listTimeDerivative_add (L : List ℤ) (f g : TimeSeries) :
    listTimeDerivative L (f+g) = listTimeDerivative L f+listTimeDerivative L g := by
  induction L with
  | nil => rfl
  | cons k L ih => simp only [listTimeDerivative_cons, ih, map_add]

theorem listTimeDerivative_sub (L : List ℤ) (f g : TimeSeries) :
    listTimeDerivative L (f-g) = listTimeDerivative L f-listTimeDerivative L g := by
  induction L with
  | nil => rfl
  | cons k L ih => simp only [listTimeDerivative_cons, ih, map_sub]

theorem listTimeDerivative_smul (L : List ℤ) (a : ℚ) (f : TimeSeries) :
    listTimeDerivative L (a • f) = a • listTimeDerivative L f := by
  induction L with
  | nil => rfl
  | cons k L ih => simp only [listTimeDerivative_cons, ih, Derivation.map_smul]

@[simp] theorem listTimeDerivative_zero (L : List ℤ) : listTimeDerivative L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [listTimeDerivative_cons, ih, map_zero]

theorem listTimeDerivative_neg_label (L : List ℤ) (f : TimeSeries)
    (h : ∃ k ∈ L, k < 0) : listTimeDerivative L f = 0 := by
  induction L with
  | nil => simp at h
  | cons l L ih =>
    obtain ⟨k, hk, hkneg⟩ := h
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [listTimeDerivative_cons, signedTimeDerivative_of_neg k hkneg]
      rfl
    · rw [listTimeDerivative_cons, ih ⟨k, hk, hkneg⟩, map_zero]

/-- Real-valued labelled derivative at the origin, with no factorial suppression. -/
def labelledCoefficient (L : List ℤ) (f : TimeSeries) : ℝ :=
  (MvPowerSeries.coeff 0 (listTimeDerivative L f) : ℚ)

theorem labelledCoefficient_perm {L M : List ℤ} (h : L.Perm M) (f : TimeSeries) :
    labelledCoefficient L f = labelledCoefficient M f := by
  rw [labelledCoefficient, labelledCoefficient, listTimeDerivative_perm h]

theorem labelledCoefficient_cons_right (k : ℤ) (L : List ℤ) (f : TimeSeries) :
    labelledCoefficient (k::L) f = labelledCoefficient L (signedTimeDerivative k f) := by
  rw [labelledCoefficient, labelledCoefficient, listTimeDerivative_cons_right]

theorem labelledCoefficient_add (L : List ℤ) (f g : TimeSeries) :
    labelledCoefficient L (f+g) = labelledCoefficient L f+labelledCoefficient L g := by
  simp only [labelledCoefficient, listTimeDerivative_add, map_add, Rat.cast_add]

theorem labelledCoefficient_sub (L : List ℤ) (f g : TimeSeries) :
    labelledCoefficient L (f-g) = labelledCoefficient L f-labelledCoefficient L g := by
  simp only [labelledCoefficient, listTimeDerivative_sub, map_sub, Rat.cast_sub]

theorem labelledCoefficient_smul (L : List ℤ) (a : ℚ) (f : TimeSeries) :
    labelledCoefficient L (a • f) = (a : ℝ)*labelledCoefficient L f := by
  simp only [labelledCoefficient, listTimeDerivative_smul, MvPowerSeries.coeff_smul,
    Rat.cast_mul]

@[simp] theorem labelledCoefficient_zero (L : List ℤ) : labelledCoefficient L 0 = 0 := by
  simp [labelledCoefficient]

theorem labelledCoefficient_neg_label (L : List ℤ) (f : TimeSeries)
    (h : ∃ k ∈ L, k < 0) : labelledCoefficient L f = 0 := by
  rw [labelledCoefficient, listTimeDerivative_neg_label L f h, map_zero, Rat.cast_zero]

/-- The actual all-descendant coefficient function of the constructed potential. -/
def tauCorrelator (L : List ℤ) : ℝ := labelledCoefficient L topologicalTauPotential

@[simp] theorem tauCorrelator_nil : tauCorrelator [] = 0 := by
  simp [tauCorrelator, labelledCoefficient]

theorem tauCorrelator_perm {L M : List ℤ} (h : L.Perm M) : tauCorrelator L = tauCorrelator M :=
  labelledCoefficient_perm h _

theorem tauCorrelator_neg_label (L : List ℤ) (h : ∃ k ∈ L, k < 0) : tauCorrelator L = 0 :=
  labelledCoefficient_neg_label L _ h

end WP.Analysis.DifferentialPolynomials
