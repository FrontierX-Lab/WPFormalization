import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Exhaustion by open prefixes turns measurable open-window evaluations
into the full Borel evaluation structure when those prefixes have finite mass. -/

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

variable {α : Type*} [MeasurableSpace α]

private theorem measurable_measure_eval_on_prefix (m : α → Measure ℝ)
    (hOpen : ∀ I : Set ℝ, IsOpen I → Measurable (fun x => m x I)) (a : ℝ)
    (hFinite : ∀ x, m x (Iio a) < ⊤) (I : Set ℝ) (hI : MeasurableSet I) :
    Measurable (fun x => m x (I ∩ Iio a)) := by
  let V := Iio a
  have hV : IsOpen V := isOpen_Iio
  let ν (x : α) := (m x).restrict V
  have hMass (x : α) : ν x univ = m x V := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  let (x : α) : IsFiniteMeasure (ν x) := ⟨(hMass x).trans_lt (hFinite x)⟩
  have hν : Measurable ν := by
    refine Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen
      (fun U hU => ?_) ?_
    · change IsOpen U at hU
      simpa only [ν, Measure.restrict_apply hU.measurableSet] using hOpen _ (hU.inter hV)
    · simpa only [hMass] using hOpen V hV
  have hEval := (Measure.measurable_coe hI).comp hν
  change Measurable (fun x => ν x I) at hEval
  simpa only [ν, Measure.restrict_apply hI] using hEval

/-- Measurability of the full Borel measure under jointly measurable open
window readouts and finite mass on every bounded-above open prefix. -/
theorem measurable_measure_of_open_windows (m : α → Measure ℝ)
    (hOpen : ∀ I : Set ℝ, IsOpen I → Measurable (fun x => m x I))
    (hFinite : ∀ x a, m x (Iio a) < ⊤) : Measurable m := by
  apply Measure.measurable_of_measurable_coe
  intro I hI
  let V (k : ℕ) : Set ℝ := Iio k
  have hMono : Monotone (fun k => I ∩ V k) := fun i j hij =>
    inter_subset_inter_right I (Iio_subset_Iio (by exact_mod_cast hij))
  have hUnion : (⋃ k, I ∩ V k) = I := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      exact hk.1
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨k, ht, hk⟩
  have hSup (x : α) : m x I = ⨆ k : ℕ, m x (I ∩ V k) :=
    (congrArg (fun S => m x S) hUnion.symm).trans hMono.measure_iUnion
  simp_rw [hSup]
  exact Measurable.iSup fun k => measurable_measure_eval_on_prefix m hOpen k
    (fun x => hFinite x k) I hI

end WP.V5.Local.BorderedWP
