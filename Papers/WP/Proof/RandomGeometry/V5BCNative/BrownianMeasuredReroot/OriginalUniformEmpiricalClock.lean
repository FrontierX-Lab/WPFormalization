import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrderStatistics
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-! The physical independent uniform clocks and their counting function. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot

/-- Lebesgue probability on the original physical unit interval. -/
def originalUniformClockMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure originalUniformClockMeasure := by
  refine ⟨?_⟩
  rw [originalUniformClockMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- An actual infinite sequence of independent original uniform clock samples. -/
def originalUniformClockSequence : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => originalUniformClockMeasure

instance : IsProbabilityMeasure originalUniformClockSequence := by
  unfold originalUniformClockSequence
  infer_instance

/-- The original sample count below a physical clock threshold. -/
def originalClockCount (n : ℕ) (p : Fin n → ℝ) (t : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => p i ≤ t).card

/-- The empirical distribution function uses the genuine sample size. -/
def originalClockEmpiricalCDF (n : ℕ) (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  (originalClockCount n p t : ℝ) / n

theorem originalClockCount_comp_perm (n : ℕ) (p : Fin n → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) : originalClockCount n (p ∘ σ) t = originalClockCount n p t := by
  unfold originalClockCount
  refine Finset.card_bijective σ σ.bijective (fun i => ?_)
  simp

theorem originalClockCount_sorted (n : ℕ) (p : Fin n → ℝ) (t : ℝ) :
    originalClockCount n (sortedOriginalUniformTimes n p) t = originalClockCount n p t :=
  originalClockCount_comp_perm n p t (Tuple.sort p)

theorem originalClockEmpiricalCDF_mono (n : ℕ) (p : Fin n → ℝ) :
    Monotone (originalClockEmpiricalCDF n p) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).trans hxy⟩) :
      originalClockCount n p x ≤ originalClockCount n p y)

/-- At each distinct order statistic, the count is exactly its original physical rank. -/
theorem originalClockCount_sorted_self (n : ℕ) (p : Fin n → ℝ) (hp : Function.Injective p)
    (i : Fin n) :
    originalClockCount n p (sortedOriginalUniformTimes n p i) = i.val + 1 := by
  let q := sortedOriginalUniformTimes n p
  have hq : StrictMono q :=
    (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)
  rw [← originalClockCount_sorted n p (q i)]
  change ((Finset.univ : Finset (Fin n)).filter fun j => q j ≤ q i).card = _
  have h : (Finset.univ : Finset (Fin n)).filter (fun j => q j ≤ q i) = Finset.Iic i := by
    ext j
    simp [hq.le_iff_le]
  rw [h, Fin.card_Iic]

/-- Read the first n actual samples of the original uniform sequence. -/
def prefixOriginalUniformClock (n : ℕ) (p : ℕ → ℝ) : Fin n → ℝ := fun i => p i.val

theorem originalClockCount_eq_sum_observations (n : ℕ) (p : ℕ → ℝ) (t : ℝ) :
    (originalClockCount n (prefixOriginalUniformClock n p) t : ℝ) =
      ∑ i ∈ Finset.range n, (Iic t).indicator (fun _ : ℝ => (1 : ℝ)) (p i) := by
  classical
  have hFun (i : Fin n) : ((Iic t).indicator (fun _ : ℝ => (1 : ℝ)) (p i.val)) =
      if prefixOriginalUniformClock n p i ≤ t then 1 else 0 := rfl
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hFun, ← Finset.sum_filter]
  simp [originalClockCount]

private def uniformClockLowerTest (t : ℝ) : ℝ → ℝ :=
  (Iic t).indicator fun _ => 1

private theorem measurable_uniformClockLowerTest (t : ℝ) : Measurable (uniformClockLowerTest t) :=
  measurable_const.indicator measurableSet_Iic

private theorem integral_uniformClockLowerTest {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x, uniformClockLowerTest t x ∂originalUniformClockMeasure = t := by
  rw [uniformClockLowerTest, integral_indicator measurableSet_Iic, integral_const, smul_eq_mul]
  unfold Measure.real
  rw [Measure.restrict_apply_univ, originalUniformClockMeasure,
    Measure.restrict_apply measurableSet_Iic, mul_one]
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    have hI : Iic (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.mpr fun _ hx => hx.2.le
    rw [hI, Real.volume_Ioo]
    norm_num
  · have hI : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt hlt⟩⟩
    rw [hI, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.1]

/-- The exact empirical CDF of the independent physical clock samples converges
almost surely to the original threshold, at every fixed threshold in the unit interval. -/
theorem originalUniformClock_empiricalCDF_ae_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂originalUniformClockSequence,
      Tendsto (fun n : ℕ => originalClockEmpiricalCDF n (prefixOriginalUniformClock n p) t)
        atTop (𝓝 t) := by
  let f := uniformClockLowerTest t
  let X (i : ℕ) (p : ℕ → ℝ) := f (p i)
  have hf : Measurable f := measurable_uniformClockLowerTest t
  have hp (i : ℕ) : MeasurePreserving (fun p : ℕ → ℝ => p i)
      originalUniformClockSequence originalUniformClockMeasure :=
    measurePreserving_eval_infinitePi _ i
  have hn : Integrable f originalUniformClockMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hInt : Integrable (X 0) originalUniformClockSequence := by
    have hm : Integrable f (originalUniformClockSequence.map (fun p : ℕ → ℝ => p 0)) := by
      rw [(hp 0).map_eq]
      exact hn
    exact hm.comp_measurable (hp 0).measurable
  have hInd : iIndepFun X originalUniformClockSequence :=
    iIndepFun_infinitePi (X := fun _ : ℕ => f) (fun _ => hf)
  have hId (i : ℕ) : IdentDistrib (X i) (X 0) originalUniformClockSequence
      originalUniformClockSequence := by
    refine ⟨(hf.comp (hp i).measurable).aemeasurable, (hf.comp (hp 0).measurable).aemeasurable, ?_⟩
    change originalUniformClockSequence.map (f ∘ fun p : ℕ → ℝ => p i) =
      originalUniformClockSequence.map (f ∘ fun p : ℕ → ℝ => p 0)
    rw [← Measure.map_map hf (hp i).measurable, ← Measure.map_map hf (hp 0).measurable,
      (hp i).map_eq, (hp 0).map_eq]
  have hLaw := strong_law_ae_real X hInt (fun _ _ hij => hInd.indepFun hij) hId
  have hMean : (∫ p, X 0 p ∂originalUniformClockSequence) = t := by
    have hm : AEStronglyMeasurable f
        (originalUniformClockSequence.map (fun p : ℕ → ℝ => p 0)) :=
      hf.aestronglyMeasurable
    have hi := integral_map (hp 0).measurable.aemeasurable hm
    rw [(hp 0).map_eq] at hi
    exact hi.symm.trans (integral_uniformClockLowerTest ht)
  rw [hMean] at hLaw
  filter_upwards [hLaw] with p h
  convert h using 1
  funext n
  rw [originalClockEmpiricalCDF, originalClockCount_eq_sum_observations]
  rfl

end WP.V5.Brownian.MeasuredReroot
