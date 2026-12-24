import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistFibre
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! The half-open box of actual edge periods is the full fundamental
domain for the independent integer twist translations. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.GenuineChildCut

variable {r : ℕ} (x : PositiveLengths r)

/-- Integer traversals of the actual primitive edge periods. -/
def physicalTwistPeriodVector (n : Fin r → ℤ) : Fin r → ℝ :=
  fun i => (n i : ℝ) * x.val i

@[instance_reducible] private def physicalTwistLatticeAction : AddAction (Fin r → ℤ) (Fin r → ℝ) where
  vadd n t := physicalTwistPeriodVector x n + t
  zero_vadd t := by
    funext i
    change physicalTwistPeriodVector x 0 i + t i = t i
    simp [physicalTwistPeriodVector]
  add_vadd n m t := by
    funext i
    change physicalTwistPeriodVector x (n+m) i + t i =
      physicalTwistPeriodVector x n i + (physicalTwistPeriodVector x m i + t i)
    simp only [physicalTwistPeriodVector, Pi.add_apply, Int.cast_add, add_mul, add_assoc]

private theorem physicalTwistLattice_domain :
    letI := physicalTwistLatticeAction x
    IsAddFundamentalDomain (Fin r → ℤ) (physicalTwistBox x) volume := by
  let _ := physicalTwistLatticeAction x
  have hMeas : MeasurableSet (physicalTwistBox x) :=
    measurableSet_physicalTwists.preimage measurable_prodMk_left
  apply IsAddFundamentalDomain.mk' hMeas.nullMeasurableSet
  intro t
  let n : Fin r → ℤ := fun i => -⌊t i / x.val i⌋
  have hFloor (i : Fin r) (j : ℤ) :
      (0 ≤ (j : ℝ)*x.val i + t i ∧ (j : ℝ)*x.val i + t i < x.val i) ↔
        ⌊t i / x.val i⌋ = -j := by
    rw [Int.floor_eq_iff, Int.cast_neg, le_div_iff₀ (x.property i), div_lt_iff₀ (x.property i)]
    constructor
    · rintro ⟨h0,h1⟩
      constructor <;> linarith [h0,h1]
    · rintro ⟨h0,h1⟩
      constructor <;> linarith [h0,h1]
  refine ⟨n,?_,?_⟩
  · apply (mem_physicalTwistBox x _).mpr
    intro i
    exact (hFloor i (n i)).mpr (neg_neg _).symm
  · intro m hm
    funext i
    have hi := (mem_physicalTwistBox x _).mp hm i
    have hf := (hFloor i (m i)).mp hi
    exact neg_injective (hf.symm.trans (by simp [n]))

/-- Summing a nonnegative Borel test over the physical integer twists and
integrating over one actual period yields the full marked twist integral.
The base twist origin may be shifted by an arbitrary real vector. -/
theorem lintegral_physicalTwistBox_periodic_sum
    (a : Fin r → ℝ) (f : (Fin r → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in physicalTwistBox x, ∑' n : Fin r → ℤ,
      f (a + physicalTwistPeriodVector x n + t) ∂volume) = ∫⁻ t, f t ∂volume := by
  let _ := physicalTwistLatticeAction x
  let _ : MeasurableConstVAdd (Fin r → ℤ) (Fin r → ℝ) :=
    ⟨fun _ => measurable_const.add measurable_id⟩
  let _ : VAddInvariantMeasure (Fin r → ℤ) (Fin r → ℝ) (volume : Measure (Fin r → ℝ)) :=
    ⟨fun n _ hs =>
      (measurePreserving_add_left volume (physicalTwistPeriodVector x n)).measure_preimage hs.nullMeasurableSet⟩
  let f' (t : Fin r → ℝ) := f (a+t)
  have hT (n : Fin r → ℤ) : Measurable (fun t : Fin r → ℝ =>
      f (a+physicalTwistPeriodVector x n+t)) :=
    hf.comp (measurable_const.add measurable_id)
  rw [lintegral_tsum fun n => (hT n).aemeasurable]
  have hSum := (physicalTwistLattice_domain x).lintegral_eq_tsum'' f'
  change (∫⁻ t, f (a+t) ∂volume) =
    ∑' n : Fin r → ℤ, ∫⁻ t in physicalTwistBox x, f (a+(physicalTwistPeriodVector x n+t)) ∂volume at hSum
  simp_rw [← add_assoc] at hSum
  exact hSum.symm.trans ((measurePreserving_add_left volume a).lintegral_comp hf)

end WP.V5.GenuineChildCut
