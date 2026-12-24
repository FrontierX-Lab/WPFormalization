import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularAddressTail

/-! Countable and finite unions of the actual small-angle events along
specified original binary addresses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC

open CoefficientRoot

def angularAddressEvent (P : (s : Shape) → Set (Coordinates s)) (a : List Bool) : Set FiniteTree :=
  {t | t.2 ∈ angularAddressCell P t.1 a}

theorem measurableSet_angularAddressEvent (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (a : List Bool) : MeasurableSet (angularAddressEvent P a) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun s => measurableSet_angularAddressCell P hP s a

theorem criticalTreeMeasure_angularAddressEvent (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (a : List Bool) (θ : ℝ) :
    criticalTreeMeasure θ (angularAddressEvent P a) = (ENNReal.ofReal (Fcrit θ))⁻¹ *
      weightedCellFamily (ENNReal.ofReal xiCrit) (fun s => angularAddressCell P s a) θ := by
  let A := angularAddressEvent P a
  have hA : MeasurableSet A := measurableSet_angularAddressEvent P hP a
  change criticalTreeMeasure θ A = _
  rw [criticalTreeMeasure,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,weightedCellFamily]
  congr 1
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA,smul_eq_mul]
  have he : Sigma.mk s ⁻¹' A = angularAddressCell P s a := rfl
  rw [he,actual_cellMeasure_dictionary]

theorem criticalTreeMeasure_smallAngleAddress_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε θ : ℝ, θ ∈ Ico 0 Real.pi → ∀ a : List Bool,
      criticalTreeMeasure θ (angularAddressEvent (originalSmallAngleRoot ε) a) ≤
        C * ENNReal.ofReal ε := by
  obtain ⟨C,hC,h⟩ := weighted_originalSmallAngleAddress_le
  refine ⟨C,hC,?_⟩
  intro ε θ hθ a
  let w := ENNReal.ofReal xiCrit
  let c := C * ENNReal.ofReal ε
  have hMass : weightedActualCells w θ = ENNReal.ofReal (Fcrit θ) := by
    rw [←actual_treeSeries_dictionary]
    exact CriticalNormalization.actual_critical_series_identification θ hθ
  have hF : (0 : ℝ≥0∞) < ENNReal.ofReal (Fcrit θ) :=
    ENNReal.ofReal_pos.mpr (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩)
  rw [criticalTreeMeasure_angularAddressEvent _ (measurableSet_originalSmallAngleRoot ε)]
  calc
    _ ≤ (ENNReal.ofReal (Fcrit θ))⁻¹ * (c * weightedActualCells w θ) :=
      mul_le_mul' le_rfl (h ε a θ hθ)
    _ = c := by
      rw [hMass,mul_left_comm,ENNReal.inv_mul_cancel hF.ne' ENNReal.ofReal_ne_top,mul_one]

/-- The finite collection of genuine binary addresses to the prescribed depth. -/
def angularAddressesThrough : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert []
      ((angularAddressesThrough n).image (List.cons false) ∪
        (angularAddressesThrough n).image (List.cons true))

theorem mem_angularAddressesThrough_iff (n : ℕ) (a : List Bool) :
    a ∈ angularAddressesThrough n ↔ a.length ≤ n := by
  induction n generalizing a with
  | zero => simp [angularAddressesThrough]
  | succ n ih =>
    cases a with
    | nil => simp [angularAddressesThrough]
    | cons b a =>
      cases b <;> simp [angularAddressesThrough, ih]

private theorem card_angularAddressesThrough_add_one_le (n : ℕ) :
    (angularAddressesThrough n).card + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num [angularAddressesThrough]
  | succ n ih =>
    have h₁ := Finset.card_insert_le [] ((angularAddressesThrough n).image (List.cons false) ∪
      (angularAddressesThrough n).image (List.cons true))
    have h₂ := Finset.card_union_le ((angularAddressesThrough n).image (List.cons false))
      ((angularAddressesThrough n).image (List.cons true))
    have h₃ := Finset.card_image_le (s := angularAddressesThrough n) (f := List.cons false)
    have h₄ := Finset.card_image_le (s := angularAddressesThrough n) (f := List.cons true)
    rw [angularAddressesThrough, pow_succ]
    omega

def angularSmallAngleThroughDepth (ε : ℝ) (n : ℕ) : Set FiniteTree :=
  ⋃ a ∈ angularAddressesThrough n, angularAddressEvent (originalSmallAngleRoot ε) a

/-- Under the actual half-angle law the small-angle tail through depth n is
bounded by the number of binary addresses times the uniform angular tail. -/
theorem criticalTreeMeasure_smallAngleThroughDepth_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε θ : ℝ, θ ∈ Ico 0 Real.pi → ∀ n : ℕ,
      criticalTreeMeasure θ (angularSmallAngleThroughDepth ε n) ≤
        (2 : ℝ≥0∞) ^ (n + 1) * (C * ENNReal.ofReal ε) := by
  obtain ⟨C,hC,h⟩ := criticalTreeMeasure_smallAngleAddress_le
  refine ⟨C,hC,?_⟩
  intro ε θ hθ n
  have hcard : (angularAddressesThrough n).card ≤ 2 ^ (n + 1) :=
    (Nat.le_succ _).trans (card_angularAddressesThrough_add_one_le n)
  calc
    _ ≤ ∑ a ∈ angularAddressesThrough n,
        criticalTreeMeasure θ (angularAddressEvent (originalSmallAngleRoot ε) a) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ angularAddressesThrough n, C * ENNReal.ofReal ε :=
      Finset.sum_le_sum (fun a _ => h ε θ hθ a)
    _ = ((angularAddressesThrough n).card : ℝ≥0∞) * (C * ENNReal.ofReal ε) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast hcard

end WP.V5.Brownian.BC
