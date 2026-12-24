import Papers.WP.Proof.Spectral.ActualLowFamily.Complete
import Mathlib.Data.Fin.Tuple.Sort

/-! Rank all actual positive subquarter modes, retaining multiplicities by sorting the
individual basis vectors. The rank-one entry is the smallest positive energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualLowFamily

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Every mode, including every copy of an energy with higher multiplicity. -/
abbrev FullIndex := ModeIndex Γ hG (1 / 4)

/-- The sorted enumeration of the original orthonormal family. -/
def rankedIndex : Fin (Fintype.card (FullIndex Γ hG)) ≃ FullIndex Γ hG :=
  let e := (Fintype.equivFin (FullIndex Γ hG)).symm
  (Tuple.sort (modeEnergy Γ hG (1 / 4) ∘ e)).trans e

def rankedEnergy (i : Fin (Fintype.card (FullIndex Γ hG))) : ℝ :=
  modeEnergy Γ hG (1 / 4) (rankedIndex Γ hG i)

theorem rankedEnergy_mono : Monotone (rankedEnergy Γ hG) :=
  Tuple.monotone_sort (modeEnergy Γ hG (1 / 4) ∘ (Fintype.equivFin (FullIndex Γ hG)).symm)

theorem rankedEnergy_mem (i : Fin (Fintype.card (FullIndex Γ hG))) :
    rankedEnergy Γ hG i ∈ Ioo (0 : ℝ) (1 / 4) :=
  ⟨(modeEnergy_positive_le Γ hG _ _).1, (rankedIndex Γ hG i).1.val.property.2⟩

/-- One-based eigenvalue indexing with zero and all missing ranks sent to none. -/
def rankedValue (j : ℕ) : Option ℝ :=
  if hj : 1 ≤ j ∧ j ≤ Fintype.card (FullIndex Γ hG) then
    some (rankedEnergy Γ hG ⟨j - 1, by omega⟩)
  else none

theorem rankedValue_eq_iff (j : ℕ) (x : ℝ) :
    rankedValue Γ hG j = some x ↔
      ∃ i : Fin (Fintype.card (FullIndex Γ hG)), j = i.val + 1 ∧ rankedEnergy Γ hG i = x := by
  constructor
  · unfold rankedValue
    split
    · intro he
      exact ⟨⟨j - 1, by omega⟩, (Nat.sub_add_cancel (show 1 ≤ j by omega)).symm,
        Option.some.inj he⟩
    · simp
  · rintro ⟨i, rfl, rfl⟩
    unfold rankedValue
    rw [dite_eq_left (by omega)]
    rfl

/-- Sorting commutes with counting on every Borel window, not just at simple eigenvalues. -/
theorem rankedEnergy_card (f : ℝ → Prop) [DecidablePred f]
    (hf : MeasurableSet {e : ActualOperator.LowEnergy | f e.val}) :
    ((Finset.univ.filter (fun i => f (rankedEnergy Γ hG i))).card : ℝ≥0∞) =
      ActualOperator.lowEnergyMeasure Γ hG {e | f e.val} := by
  classical
  let s := energySet Γ hG (1 / 4)
  let m (e : ActualOperator.LowEnergy) :=
    Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val)
  have hc : (Finset.univ.filter (fun i => f (rankedEnergy Γ hG i))).card =
      ∑ e ∈ s, if f e.val then m e else 0 := by
    refine Eq.trans (b := ∑ i, if f (rankedEnergy Γ hG i) then (1 : ℕ) else 0) ?_ ?_
    · simp only [Finset.sum_boole, Nat.cast_id]
    refine ((rankedIndex Γ hG).sum_comp (fun i => if f (modeEnergy Γ hG (1 / 4) i) then
      (1 : ℕ) else 0)).trans ?_
    change (∑ i : (Σ e : ↥s, Fin (m e.val)), if f i.1.val.val then (1 : ℕ) else 0) = _
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (Finset.sum_coe_sort s (fun e => if f e.val then m e else 0))
    apply Finset.sum_congr rfl
    intro e _
    change (∑ _i : Fin (m e.val), if f e.val.val then (1 : ℕ) else 0) = _
    by_cases h : f e.val.val <;> simp [h]
  rw [hc, Nat.cast_sum, ActualOperator.lowEnergyMeasure, Measure.sum_apply _ hf]
  symm
  refine (tsum_eq_sum (s := s) fun e he => ?_).trans ?_
  · by_cases hp : 0 < e.val
    · have hn : ¬ IsEigenvalue (ActualOperator.laplacian Γ hG) e.val :=
        fun hi => he ((mem_energySet Γ hG _ _).mpr ⟨hp, e.property.2.le, hi⟩)
      rw [ite_eq_left hp, multiplicity_eq_zero_of_not_eigenvalue _ _ hn, zero_smul]
      rfl
    · rw [ite_eq_right hp]
      rfl
  · apply Finset.sum_congr rfl
    intro e he
    let := ActualOperator.finite_area_eigenspaces Γ hG e.val
    have hp := ((mem_energySet Γ hG _ _).mp he).1
    rw [ite_eq_left hp, Measure.smul_apply, PartialSpectral.multiplicity,
      extendedDimension_eq_finrank, Measure.dirac_apply' _ hf]
    by_cases h : f e.val <;> simp [m, h]

/-- For any lower interval the event at one-based rank j is exactly the inclusive
threshold on the total multiplicity in that interval. -/
theorem rankedValue_mem_iff (j : ℕ) (hj : 1 ≤ j) (f : ℝ → Prop)
    (hdown : ∀ x y, x ≤ y → f y → f x)
    (hf : MeasurableSet {e : ActualOperator.LowEnergy | f e.val}) :
    (∃ x, rankedValue Γ hG j = some x ∧ f x) ↔
      (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Γ hG {e | f e.val} := by
  classical
  rw [← rankedEnergy_card Γ hG f hf, Nat.cast_le]
  unfold rankedValue
  split
  next hb =>
    let i : Fin (Fintype.card (FullIndex Γ hG)) := ⟨j - 1, by omega⟩
    have h := Fin.lt_card_filter_univ_iff_apply_of_imp (fun k => f (rankedEnergy Γ hG k))
      (fun _ _ hk => hdown _ _ (rankedEnergy_mono Γ hG hk)) (j := i)
    change (∃ x, some (rankedEnergy Γ hG i) = some x ∧ f x) ↔ _
    simp only [Option.some.injEq, exists_eq_left']
    rw [← h]
    change j - 1 < _ ↔ _
    omega
  next hb =>
    have hmax := Finset.card_filter_le Finset.univ (fun k => f (rankedEnergy Γ hG k))
    rw [Finset.card_univ, Fintype.card_fin] at hmax
    simp only [reduceCtorEq, false_and, exists_false, false_iff]
    omega

end WP.V5.Spectral.ActualLowFamily
