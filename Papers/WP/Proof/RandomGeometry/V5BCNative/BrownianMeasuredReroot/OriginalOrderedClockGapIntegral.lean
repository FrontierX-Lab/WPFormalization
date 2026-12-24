import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderedClockSimplex
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformExcursionHeight

/-! Integrating actual contour gap density factors over genuinely ordered physical sample
times is the original time simplex convolution in the physical gap lengths. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Successive physical durations between the sample times and the two fixed endpoints. -/
def originalClockGaps : (n : ℕ) → ℝ → V n → V (n + 1)
  | 0, T, _ => fun _ => T
  | n + 1, T, p =>
    Fin.cons (p 0) (originalClockGaps n (T - p 0) (fun i => p i.succ - p 0))

theorem continuous_originalClockGaps (n : ℕ) :
    Continuous (fun q : ℝ × V n => originalClockGaps n q.1 q.2) := by
  induction n with
  | zero =>
    exact continuous_pi fun _ => continuous_fst
  | succ n ih =>
    have hFirst : Continuous (fun q : ℝ × V (n + 1) => q.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have hTail : Continuous (fun q : ℝ × V (n + 1) =>
        (q.1 - q.2 0, fun i : Fin n => q.2 i.succ - q.2 0)) :=
      (continuous_fst.sub hFirst).prodMk (continuous_pi fun i =>
        ((continuous_apply i.succ).comp continuous_snd).sub hFirst)
    refine continuous_pi fun i => Fin.cases hFirst (fun j => ?_) i
    change Continuous (fun q : ℝ × V (n + 1) =>
      originalClockGaps n (q.1 - q.2 0) (fun i => q.2 i.succ - q.2 0) j)
    exact ((continuous_apply j).comp ih).comp hTail

theorem originalClockGaps_appendOriginalClockOrigin (n : ℕ) (T r : ℝ) (p : V n) :
    originalClockGaps (n + 1) T (appendOriginalClockOrigin n (r, p)) =
      Fin.cons r (originalClockGaps n (T - r) p) := by
  have hTail : (fun i : Fin n => r + p i - r) = p := by
    funext i
    ring
  simp only [originalClockGaps, appendOriginalClockOrigin, Fin.cons_zero, Fin.cons_succ, hTail]

theorem originalClockGaps_pos (n : ℕ) {T : ℝ} (hT : 0 < T)
    {p : V n} (hp : p ∈ originalOrderedClockTimes T n) (i : Fin (n + 1)) :
    0 < originalClockGaps n T p i := by
  induction n generalizing T with
  | zero => exact hT
  | succ n ih =>
    let r := p 0
    let q : V n := fun i => p i.succ - r
    have hP : p = appendOriginalClockOrigin n (r, q) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · change p k.succ = r + (p k.succ - r)
        ring
    rw [hP] at hp ⊢
    obtain ⟨hr, hq⟩ := (appendOriginalClockOrigin_mem_iff T n r q).1 hp
    rw [originalClockGaps_appendOriginalClockOrigin]
    refine Fin.cases hr.1 (fun j => ?_) i
    exact ih (sub_pos.mpr hr.2) hq j

/-- The total physical duration of all the genuine observed gaps is the fixed clock length. -/
theorem sum_originalClockGaps (n : ℕ) (T : ℝ) (p : V n) :
    ∑ i, originalClockGaps n T p i = T := by
  induction n generalizing T with
  | zero => simp [originalClockGaps]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change p 0 + (∑ i, originalClockGaps n (T - p 0) (fun j => p j.succ - p 0) i) = T
    rw [ih]
    ring

/-- The density product of all true physical gaps at the given observed clock times. -/
def originalClockGapProduct (n : ℕ) (T : ℝ) (d : V (n + 1)) (p : V n) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (contourGapDensity (originalClockGaps n T p i).toNNReal (d i))

theorem measurable_originalClockGapProduct (n : ℕ) :
    Measurable (fun q : ℝ × V n × V (n + 1) => originalClockGapProduct n q.1 q.2.2 q.2.1) := by
  have hG : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal
      (contourGapDensity q.1.toNNReal q.2)) := by
    unfold contourGapDensity gaussianPDFReal
    fun_prop
  have hTime := (continuous_originalClockGaps n).measurable.comp
    (measurable_fst.prodMk
      (measurable_snd.fst : Measurable (fun q : ℝ × V n × V (n+1) => q.2.1)))
  unfold originalClockGapProduct
  exact Finset.measurable_prod _ fun i _ => hG.comp
    (((measurable_pi_apply i).comp hTime).prodMk ((measurable_pi_apply i).comp measurable_snd.snd))

private theorem originalClockGapProduct_succ (n : ℕ) (T r : ℝ)
    (d : V (n + 2)) (p : V n) :
    originalClockGapProduct (n + 1) T d (appendOriginalClockOrigin n (r, p)) =
      ENNReal.ofReal (contourGapDensity r.toNNReal (d 0)) *
        originalClockGapProduct n (T - r) (fun i => d i.succ) p := by
  unfold originalClockGapProduct
  rw [originalClockGaps_appendOriginalClockOrigin, Fin.prod_univ_succ]
  rfl

private theorem contourGapTimeSimplex_ofFn_succ (n : ℕ) (T : ℝ) (d : V (n + 2)) :
    contourGapTimeSimplex T (List.ofFn d) =
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal (contourGapDensity r.toNNReal (d 0)) *
        contourGapTimeSimplex (T - r) (List.ofFn fun i : Fin (n + 1) => d i.succ) := by
  rw [List.ofFn_succ (f := d), List.ofFn_succ (f := fun i : Fin (n + 1) => d i.succ)]
  rfl

set_option maxHeartbeats 600000 in
-- The dimension of the ordered clock changes inside the restricted product integral.
/-- The actual product of physical contour gap densities has the original time-simplex
integral under the unnormalized strict ordered clock law. -/
theorem original_orderedClockGapProduct_lintegral (n : ℕ) (T : ℝ) (d : V (n + 1)) :
    (∫⁻ p in originalOrderedClockTimes T n, originalClockGapProduct n T d p) =
      contourGapTimeSimplex T (List.ofFn d) := by
  induction n generalizing T with
  | zero =>
    let p : V 0 := fun i => Fin.elim0 i
    have hu : originalOrderedClockTimes T 0 = univ := by
      ext q
      simp only [originalOrderedClockTimes, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hv : (volume : Measure (V 0)) = Measure.dirac p := Measure.volume_pi_eq_dirac p
    let c := ENNReal.ofReal (contourGapDensity T.toNNReal (d 0))
    have hJ : originalClockGapProduct 0 T d = fun _ => c := by
      funext q
      simp [originalClockGapProduct, originalClockGaps, c]
    rw [hJ, hu, Measure.restrict_univ, hv, lintegral_dirac' p measurable_const,
      List.ofFn_succ (f := d), List.ofFn_zero]
    rfl
  | succ n ih =>
    have hMap : Measurable (fun q : V (n + 1) => (T, q, d)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hProd : Measurable (originalClockGapProduct (n + 1) T d) := by
      change Measurable ((fun q : ℝ × V (n+1) × V (n+2) =>
        originalClockGapProduct (n + 1) q.1 q.2.2 q.2.1) ∘ fun q => (T, q, d))
      exact (measurable_originalClockGapProduct (n + 1)).comp hMap
    rw [original_orderedClockTimes_first_lintegral T n _ hProd, contourGapTimeSimplex_ofFn_succ]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp_rw [originalClockGapProduct_succ]
    let g (q : V n) : ℝ × V n × V (n + 1) := (T - r, q, fun i => d i.succ)
    have hg : Measurable g := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hTail : Measurable (originalClockGapProduct n (T - r) (fun i => d i.succ)) := by
      change Measurable ((fun q : ℝ × V n × V (n+1) =>
        originalClockGapProduct n q.1 q.2.2 q.2.1) ∘ g)
      exact (measurable_originalClockGapProduct n).comp hg
    rw [lintegral_const_mul _ hTail, ih]

end WP.V5.Brownian.MeasuredReroot
