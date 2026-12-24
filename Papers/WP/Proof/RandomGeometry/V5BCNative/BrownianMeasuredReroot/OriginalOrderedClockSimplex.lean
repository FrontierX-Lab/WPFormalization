import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrderStatistics

/-! Exact first-gap disintegration of Lebesgue measure on the true physical ordered
sample times. The remaining clock coordinates are translated by the original first time. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Strictly ordered sample times on a physical time interval of length (T). -/
def originalOrderedClockTimes (T : ℝ) (n : ℕ) : Set (V n) :=
  {p | (∀ i, p i ∈ Ioo (0 : ℝ) T) ∧ StrictMono p}

theorem measurableSet_originalOrderedClockTimes (T : ℝ) (n : ℕ) :
    MeasurableSet (originalOrderedClockTimes T n) := by
  have h : originalOrderedClockTimes T n =
      (⋂ i : Fin n, (fun p : V n => p i) ⁻¹' Ioo (0 : ℝ) T) ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {p : V n | p i < p j} := by
    ext p
    simp only [originalOrderedClockTimes, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    rfl
  rw [h]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

/-- The actual first time and the remaining times measured from it. -/
def appendOriginalClockOrigin (n : ℕ) (p : ℝ × V n) : V (n + 1) :=
  Fin.cons p.1 (fun i => p.1 + p.2 i)

theorem measurePreserving_appendOriginalClockOrigin (n : ℕ) :
    MeasurePreserving (appendOriginalClockOrigin n) := by
  let split : V (n + 1) ≃ᵐ ℝ × V n :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hSplit : MeasurePreserving split := volume_preserving_piFinSuccAbove _ _
  have hTranslate (r : ℝ) : MeasurePreserving (fun q : V n => fun i => r + q i) := by
    refine volume_preserving_pi (f := fun _ : Fin n => fun x : ℝ => r + x) ?_
    intro _
    exact ⟨continuous_const.add continuous_id |>.measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) r⟩
  have hShear : MeasurePreserving (fun q : ℝ × V n => (q.1, fun i => q.1 + q.2 i)) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (μc := (volume : Measure (V n))) (μd := (volume : Measure (V n)))
      (g := fun (r : ℝ) (q : V n) i => r + q i) ?_ ?_
    · exact measurable_pi_iff.mpr fun i => measurable_fst.add
        ((measurable_pi_apply i).comp measurable_snd)
    · exact ae_of_all _ fun r => (hTranslate r).map_eq
  convert (hSplit.symm split).comp hShear using 1
  funext p
  change _ = @Fin.insertNth n (fun _ : Fin (n + 1) => ℝ) 0 p.1 (fun i => p.1 + p.2 i)
  rw [Fin.insertNth_zero', appendOriginalClockOrigin]

theorem appendOriginalClockOrigin_mem_iff (T : ℝ) (n : ℕ) (r : ℝ) (p : V n) :
    appendOriginalClockOrigin n (r, p) ∈ originalOrderedClockTimes T (n + 1) ↔
      r ∈ Ioo 0 T ∧ p ∈ originalOrderedClockTimes (T - r) n := by
  constructor
  · rintro ⟨hI, hMono⟩
    refine ⟨hI 0, ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
    · have h := hMono (Fin.succ_pos i)
      change r < r + p i at h
      linarith
    · have h := (hI i.succ).2
      change r + p i < T at h
      linarith
    · intro i j hij
      have h := hMono (Fin.succ_lt_succ_iff.mpr hij)
      change r + p i < r + p j at h
      linarith
  · rintro ⟨hr, hp, hMono⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases hr (fun j => ?_) i
      change 0 < r + p j ∧ r + p j < T
      exact ⟨by linarith [hr.1, (hp j).1], by linarith [(hp j).2]⟩
    · intro i j hij
      refine Fin.cases ?_ (fun i => ?_) i hij
      · refine Fin.cases (fun hn => (lt_irrefl _ hn).elim) (fun j _ => ?_) j
        change r < r + p j
        linarith [(hp j).1]
      · refine Fin.cases (fun hn => (not_lt_of_ge (Fin.zero_le _ ) hn).elim) (fun j h => ?_) j
        change r + p i < r + p j
        linarith [hMono (Fin.succ_lt_succ_iff.mp h)]

/-- Integrate over the actual first time and remaining translated clock, with no
Jacobian factor and with both original unit boundary conditions retained. -/
theorem original_orderedClockTimes_first_lintegral (T : ℝ) (n : ℕ)
    (F : V (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in originalOrderedClockTimes T (n + 1), F p) =
      ∫⁻ r in Ioo 0 T, ∫⁻ p in originalOrderedClockTimes (T - r) n,
        F (appendOriginalClockOrigin n (r, p)) := by
  let E := originalOrderedClockTimes T (n + 1)
  let g := appendOriginalClockOrigin n
  let A := g ⁻¹' E
  have hg := measurePreserving_appendOriginalClockOrigin n
  have hE : MeasurableSet E := measurableSet_originalOrderedClockTimes T (n + 1)
  have hA : MeasurableSet A := hg.measurable hE
  have hcomp : Measurable (fun p : ℝ × V n => F (g p)) := hF.comp hg.measurable
  have hProd : Measurable (A.indicator fun p : ℝ × V n => F (g p)) := hcomp.indicator hA
  change (∫⁻ p in E, F p) = _
  rw [← hg.setLIntegral_comp_preimage hE hF]
  change (∫⁻ p in A, F (g p)) = _
  rw [← lintegral_indicator hA]
  change (∫⁻ p, A.indicator (fun q => F (g q)) p
    ∂((volume : Measure ℝ).prod (volume : Measure (V n)))) = _
  rw [lintegral_prod _ hProd.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo (0 : ℝ) T
  · rw [Set.indicator_of_mem hr,
      ← lintegral_indicator (measurableSet_originalOrderedClockTimes _ _)]
    refine lintegral_congr fun p => ?_
    have h : (r, p) ∈ A ↔ p ∈ originalOrderedClockTimes (T - r) n :=
      (appendOriginalClockOrigin_mem_iff T n r p).trans (and_iff_right hr)
    by_cases hp : p ∈ originalOrderedClockTimes (T - r) n
    · rw [Set.indicator_of_mem (h.mpr hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (fun hA => hp (h.mp hA)), Set.indicator_of_notMem hp]
  · rw [Set.indicator_of_notMem hr]
    calc
      _ = ∫⁻ _ : V n, (0 : ℝ≥0∞) := by
        refine lintegral_congr fun p => Set.indicator_of_notMem (fun hp => hr ?_) _
        exact ((appendOriginalClockOrigin_mem_iff T n r p).mp hp).1
      _ = _ := lintegral_zero

end WP.V5.Brownian.MeasuredReroot
