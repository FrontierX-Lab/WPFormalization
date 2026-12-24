import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleRoot

/-! A uniform original root-angle bound transfers along any fixed binary
address, including addresses behind arbitrary retained side branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC

open CoefficientRoot
open WP.V5.BC (Angle splitBranch)

/-- The actual coordinate section at the given fixed binary address.
An unavailable address gives the empty section. -/
def angularAddressCell (P : (s : Shape) → Set (Coordinates s)) :
    (s : Shape) → List Bool → Set (Coordinates s)
  | s, [] => P s
  | .nil, _ :: _ => ∅
  | .node () l r, false :: p => leftCoordinates l r ⁻¹' angularAddressCell P l p
  | .node () l r, true :: p => rightCoordinates l r ⁻¹' angularAddressCell P r p

@[simp] theorem angularAddressCell_nil (P : (s : Shape) → Set (Coordinates s)) (s : Shape) :
    angularAddressCell P s [] = P s := by cases s <;> rfl

theorem measurableSet_angularAddressCell (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (s : Shape) (a : List Bool) :
    MeasurableSet (angularAddressCell P s a) := by
  induction a generalizing s with
  | nil => simpa only [angularAddressCell_nil] using hP s
  | cons b a ih =>
    cases s with
    | nil => exact MeasurableSet.empty
    | node u l r =>
      cases u
      cases b
      · exact (ih l).preimage (WP.V5.BC.measurable_leftCoordinates l r)
      · exact (ih r).preimage (WP.V5.BC.measurable_rightCoordinates l r)

private def weightedAngularAddressCell (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s))
    (a : List Bool) (θ : ℝ) : ℝ≥0∞ :=
  weightedCellFamily q (fun s => angularAddressCell P s a) θ

private theorem weightedAngularAddressCell_cons (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (b : Bool) (a : List Bool) (θ : ℝ)
    (hθ : θ ∈ Ico 0 Real.pi) :
    weightedAngularAddressCell q P (b :: a) θ =
      ∫⁻ z : Angle, if θ < z.1 + z.2 ∧ z.1 + z.2 < Real.pi then
        if b then weightedActualCells q z.1 * weightedAngularAddressCell q P a z.2
        else weightedAngularAddressCell q P a z.1 * weightedActualCells q z.2
        else 0 := by
  have hA (s : Shape) := measurableSet_angularAddressCell P hP s a
  unfold weightedAngularAddressCell
  rw [weightedCellFamily,actual_shape_tsum_split]
  simp only [angularAddressCell,measure_empty,mul_zero,zero_add]
  cases b with
  | false =>
    have h := actual_branch_weight_of_cell_families q θ hθ univ
      (fun l => angularAddressCell P l a) (fun _ => univ)
      MeasurableSet.univ hA (fun _ => MeasurableSet.univ)
    simp only [mem_univ,true_and, weightedCellFamily_univ] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← h]
    apply tsum_congr
    intro l
    apply tsum_congr
    intro r
    have hSet : angularAddressCell P (.node () l r) (false :: a) =
        splitBranch l r ⁻¹' ((univ : Set Angle) ×ˢ angularAddressCell P l a ×ˢ
          (univ : Set (Coordinates r))) := by
      ext x
      simp only [angularAddressCell, mem_preimage, mem_prod, mem_univ, true_and, and_true,
        WP.V5.BC.splitBranch_apply]
      rfl
    rw [hSet]
  | true =>
    have h := actual_branch_weight_of_cell_families q θ hθ univ
      (fun _ => univ) (fun r => angularAddressCell P r a)
      MeasurableSet.univ (fun _ => MeasurableSet.univ) hA
    simp only [mem_univ,true_and, weightedCellFamily_univ] at h
    simp only [ite_true]
    rw [← h]
    apply tsum_congr
    intro l
    apply tsum_congr
    intro r
    have hSet : angularAddressCell P (.node () l r) (true :: a) =
        splitBranch l r ⁻¹' ((univ : Set Angle) ×ˢ (univ : Set (Coordinates l)) ×ˢ
          angularAddressCell P r a) := by
      ext x
      simp only [angularAddressCell, mem_preimage, mem_prod, mem_univ, true_and,
        WP.V5.BC.splitBranch_apply]
      rfl
    rw [hSet]

/-- A uniform original first-angle bound holds at every prescribed binary
address with the same multiplicative constant. -/
theorem weightedAngularAddressCell_le_of_root (q : ℝ≥0∞)
    (P : (s : Shape) → Set (Coordinates s)) (hP : ∀ s, MeasurableSet (P s)) (C : ℝ≥0∞)
    (hRoot : ∀ θ ∈ Ico 0 Real.pi, weightedCellFamily q P θ ≤ C * weightedActualCells q θ)
    (a : List Bool) (θ : ℝ) :
    weightedCellFamily q (fun s => angularAddressCell P s a) θ ≤ C * weightedActualCells q θ := by
  change weightedAngularAddressCell q P a θ ≤ _
  induction a generalizing θ with
  | nil =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · simpa only [weightedAngularAddressCell,angularAddressCell_nil] using hRoot θ hθ
    · exact (weightedCellFamily_le_weightedActualCells q _ θ).trans
        (by rw [actual_weightedCells_zero_outside_incoming q θ hθ]; simp)
  | cons b a ih =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · rw [weightedAngularAddressCell_cons q P hP b a θ hθ, weightedActualCells_equation q θ hθ]
      let f (z : Angle) := if θ < z.1 + z.2 ∧ z.1 + z.2 < Real.pi
        then weightedActualCells q z.1 * weightedActualCells q z.2 else 0
      have hf : Measurable f := Measurable.ite
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
        (((weightedActualCells_measurable q).comp measurable_fst).mul
          ((weightedActualCells_measurable q).comp measurable_snd)) measurable_const
      calc
        _ ≤ ∫⁻ z, C * f z := by
          apply lintegral_mono
          intro z
          change (if θ < z.1 + z.2 ∧ z.1 + z.2 < Real.pi then
            if b then weightedActualCells q z.1 * weightedAngularAddressCell q P a z.2
            else weightedAngularAddressCell q P a z.1 * weightedActualCells q z.2
            else 0) ≤ C * f z
          by_cases hz : θ < z.1 + z.2 ∧ z.1 + z.2 < Real.pi
          · have hF : f z = weightedActualCells q z.1 * weightedActualCells q z.2 :=
              ite_eq_left hz
            rw [hF, ite_eq_left hz]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
              exact mul_le_mul' (ih z.1) le_rfl
            · simp only [ite_true, mul_left_comm C]
              exact mul_le_mul' le_rfl (ih z.2)
          · simp [hz,f]
        _ ≤ _ := by
          rw [lintegral_const_mul _ hf]
          exact mul_le_mul' le_rfl le_add_self
    · exact (weightedCellFamily_le_weightedActualCells q _ θ).trans
        (by rw [actual_weightedCells_zero_outside_incoming q θ hθ]; simp)

/-- In particular, each original angular coordinate reached along any
fixed binary path has the same small-angle tail bound as the true root. -/
theorem weighted_originalSmallAngleAddress_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε : ℝ, ∀ a : List Bool, ∀ θ ∈ Ico 0 Real.pi,
      weightedCellFamily (ENNReal.ofReal xiCrit)
        (fun s => angularAddressCell (originalSmallAngleRoot ε) s a) θ ≤
        (C * ENNReal.ofReal ε) * weightedActualCells (ENNReal.ofReal xiCrit) θ := by
  obtain ⟨C,hC,h⟩ := weighted_originalSmallAngleRoot_le
  exact ⟨C,hC,fun ε a θ _ => weightedAngularAddressCell_le_of_root _ _
    (measurableSet_originalSmallAngleRoot ε) _ (h ε) a θ⟩

end WP.V5.Brownian.BC
