import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformClockQuantile

/-! The exact finite marginal of the original infinite clock source and its actual
order ranks. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot

private def finRangeClockEquiv (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  invFun j := ⟨j.val, Finset.mem_range.mp j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The original sequence prefix has exactly the product of the actual one-time uniform law. -/
theorem originalUniformClockSequence_prefix_measurePreserving (n : ℕ) :
    MeasurePreserving (prefixOriginalUniformClock n) originalUniformClockSequence
      (Measure.pi fun _ : Fin n => originalUniformClockMeasure) := by
  let e := finRangeClockEquiv n
  let I := Finset.range n
  let q : (↥I → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hR : MeasurePreserving I.restrict originalUniformClockSequence
      (Measure.pi fun _ : ↥I => originalUniformClockMeasure) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hQ : MeasurePreserving q (Measure.pi fun _ : ↥I => originalUniformClockMeasure)
      (Measure.pi fun _ : Fin n => originalUniformClockMeasure) :=
    measurePreserving_piCongrLeft (fun _ => originalUniformClockMeasure) e.symm
  convert hQ.comp hR using 1
  funext p i
  change p i.val = q (I.restrict p) i
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ)
    (I.restrict p) (e i)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- Every genuine sample lies in the unit clock almost surely. -/
theorem originalUniformClockSequence_ae_mem_unit :
    ∀ᵐ p ∂originalUniformClockSequence, ∀ i : ℕ, p i ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hi : MeasurePreserving (fun p : ℕ → ℝ => p i)
      originalUniformClockSequence originalUniformClockMeasure :=
    measurePreserving_eval_infinitePi _ i
  have h : ∀ᵐ x ∂originalUniformClockMeasure, x ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  rw [← hi.map_eq] at h
  exact (ae_map_iff hi.measurable.aemeasurable measurableSet_Ioo).1 h

private theorem measurableSet_prefixOriginalUniformClock_injective (n : ℕ) :
    MeasurableSet {p : Fin n → ℝ | Function.Injective p} := by
  have h : {p : Fin n → ℝ | Function.Injective p} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {p | p i = p j}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h i j hne he => hne (h he), fun h i j he => by
      by_contra hne
      exact h i j hne he⟩
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- All finite original prefixes have distinct actual time coordinates almost surely. -/
theorem originalUniformClockSequence_ae_prefix_injective :
    ∀ᵐ p ∂originalUniformClockSequence,
      ∀ n, Function.Injective (prefixOriginalUniformClock n p) := by
  rw [ae_all_iff]
  intro n
  let C : Set (Fin n → ℝ) := univ.pi fun _ => Ioo 0 1
  have hProd : Measure.pi (fun _ : Fin n => originalUniformClockMeasure) =
      (volume : Measure (Fin n → ℝ)).restrict C :=
    (Measure.restrict_pi_pi _ _).symm
  have h : ∀ᵐ p ∂(Measure.pi fun _ : Fin n => originalUniformClockMeasure),
      Function.Injective p := by
    rw [hProd]
    exact ae_restrict_of_ae (ae_injective_finRealCoordinates n)
  have hMP := originalUniformClockSequence_prefix_measurePreserving n
  rw [← hMP.map_eq] at h
  exact (ae_map_iff hMP.measurable.aemeasurable
    (measurableSet_prefixOriginalUniformClock_injective n)).1 h

/-- All ordered original sample times approach their uniform rank grid uniformly. -/
theorem originalUniformClockSequence_ae_ordered_rank_close :
    ∀ᵐ p ∂originalUniformClockSequence, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
        |sortedOriginalUniformTimes n (prefixOriginalUniformClock n p) i -
          ((i.val : ℝ) + 1) / n| < ε := by
  filter_upwards [originalUniformClock_empiricalCDF_ae_uniform,
    originalUniformClockSequence_ae_mem_unit, originalUniformClockSequence_ae_prefix_injective]
    with p hp hpI hpD
  intro ε hε
  filter_upwards [hp ε hε] with n hN
  intro i
  let q := prefixOriginalUniformClock n p
  let t := sortedOriginalUniformTimes n q i
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have hi := hpI (Tuple.sort q i).val
    exact ⟨hi.1.le, hi.2.le⟩
  have h := hN t ht
  change |originalClockEmpiricalCDF n q t - t| < ε at h
  rw [originalClockEmpiricalCDF, originalClockCount_sorted_self n q (hpD n) i] at h
  rw [Nat.cast_add, Nat.cast_one, abs_sub_comm] at h
  exact h

end WP.V5.Brownian.MeasuredReroot
