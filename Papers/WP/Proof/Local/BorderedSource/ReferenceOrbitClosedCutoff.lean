import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitCount
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Continuity

/-! Closed cutoffs of the actual fixed-curve orbit are Borel using the
finite length window of the same primitive catalogue. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource (GeometricMarkingGroup)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (M : GeometricMarkingGroup P) (b : Deck R.val)

private theorem closed_cutoff_eq_iInf {ι : Type*} (f : ι → ℝ) (c : ℝ)
    (hFinite : Set.Finite {w | f w < c + 1}) :
    (∑' w : ι, if f w ≤ c then (1 : ℝ≥0∞) else 0) =
      ⨅ m : ℕ, ∑' w : ι, if f w < c + 1 / ((m : ℝ) + 1) then (1 : ℝ≥0∞) else 0 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have hMeas (s : Set ι) : MeasurableSet s := trivial
  let _ : MeasurableSingletonClass ι := ⟨fun w => hMeas {w}⟩
  let μ : Measure ι := Measure.count
  let s (m : ℕ) : Set ι := {w | f w < c + 1 / ((m : ℝ) + 1)}
  let t : Set ι := {w | f w ≤ c}
  have hμ (A : Set ι) : μ A = ∑' w : ι, if w ∈ A then (1 : ℝ≥0∞) else 0 := by
    rw [←lintegral_count]
    have hI : (fun w : ι => if w ∈ A then (1 : ℝ≥0∞) else 0) = A.indicator (fun _ => 1) := by
      funext w
      rw [indicator_apply]
    rw [hI,lintegral_indicator (hMeas A),lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hInter : (⋂ m, s m) = t := by
    ext w
    simp only [mem_iInter,s,t,mem_ofPred_eq]
    constructor
    · intro h
      apply le_of_not_gt
      intro hw
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
      exact (not_lt_of_ge (by linarith [hm])) (h m)
    · intro hw m
      have hPos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hAnti : Antitone s := by
    intro i j hij w hw
    have hDen : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    have hLe := one_div_le_one_div_of_le (show 0 < (i : ℝ) + 1 from by positivity) hDen
    have hBound : c + 1 / ((j : ℝ) + 1) ≤ c + 1 / ((i : ℝ) + 1) := by linarith only [hLe]
    exact (show f w < c + 1 / ((j : ℝ) + 1) from hw).trans_le hBound
  have hFinite0 : μ (s 0) ≠ ⊤ := by
    apply ne_of_lt
    apply (Measure.count_apply_lt_top' (hMeas (s 0))).mpr
    simpa only [s,Nat.cast_zero,zero_add,div_one] using hFinite
  have hMain := hAnti.measure_iInter (μ:=μ) (fun m => (hMeas (s m)).nullMeasurableSet) ⟨0,hFinite0⟩
  rw [hInter,hμ] at hMain
  simp only [hμ,s,t,mem_ofPred_eq] at hMain
  exact hMain

/-- The exact non-strict length count is measurable as a decreasing count of
strict windows as soon as the original native short catalogue is finite. -/
theorem referenceOrbitLengthTest_le_measurable (c : ℝ)
    (hFinite : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      Set.Finite {w : ReferenceWordOrbit M b | referenceWordLength ρ w.val < c+1}) :
    Measurable (referenceOrbitLengthTest (L:=L) M b (fun t => if t ≤ c then 1 else 0)) := by
  have hOpen : ∀ m : ℕ, Measurable (referenceOrbitLengthTest (L:=L) M b
      (fun t => if t < c + 1 / ((m : ℝ) + 1) then 1 else 0)) :=
    fun m => referenceOrbitLengthTest_lt_measurable M b _
  have hEq : referenceOrbitLengthTest (L:=L) M b (fun t => if t ≤ c then 1 else 0) =
      fun X => ⨅ m : ℕ, referenceOrbitLengthTest M b
        (fun t => if t < c + 1 / ((m : ℝ) + 1) then 1 else 0) X := by
    funext X
    induction X using Quot.ind with
    | _ ρ =>
      change referenceOrbitLengthTest M b (fun t => if t ≤ c then 1 else 0) (BorderedWP.toModuli ρ) =
        ⨅ m : ℕ, referenceOrbitLengthTest M b
          (fun t => if t < c + 1 / ((m : ℝ) + 1) then 1 else 0) (BorderedWP.toModuli ρ)
      simpa only [referenceOrbitLengthTest_toModuli] using
        closed_cutoff_eq_iInf (fun w : ReferenceWordOrbit M b => referenceWordLength ρ w.val)
          c (hFinite ρ)
  rw [hEq]
  exact Measurable.iInf hOpen

end WP.V5.Local.BorderedSource
