import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A nonzero real analytic defect on a connected product coordinate domain has null zeros. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory MeasureTheory.Measure Filter Topology

namespace WP.V5.Brownian.BC

/-- A nonzero analytic function on a connected real interval has no zeros almost everywhere
for the usual restricted Lebesgue measure. -/
theorem real_analytic_interval_ae_ne_zero (J : Set ℝ) (hJ : MeasurableSet J)
    (hc : IsPreconnected J) (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f J)
    (hNonzero : ∃ x ∈ J, f x ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict J, f x ≠ 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with hZero | hOutside
  · obtain ⟨x,hx,hX⟩ := hNonzero
    exact (hX (hZero hx)).elim
  · exact ae_restrict_le_codiscreteWithin hJ hOutside

private theorem analytic_const_fin_cons {d : ℕ} (s : ℝ) (x : Fin d → ℝ) :
    AnalyticAt ℝ (fun y : Fin d → ℝ => @Fin.cons d (fun _ => ℝ) s y) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (analyticAt_const (v := s) (x := x))
  · have hEval : (fun y : Fin d → ℝ => y j) =
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) → ℝ) := by
      funext y
      rfl
    simp only [Fin.cons_succ,hEval]
    exact (ContinuousLinearMap.proj (R := ℝ) j).analyticAt x

private theorem analytic_fin_cons_const {d : ℕ} (s : ℝ) (x : Fin d → ℝ) :
    AnalyticAt ℝ (fun t : ℝ => @Fin.cons d (fun _ => ℝ) t x) s := by
  apply AnalyticAt.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [show (fun x : ℝ => x) = id from rfl]
    exact analyticAt_id
  · simpa only [Fin.cons_succ] using (analyticAt_const (v := x j) (x := s))

private theorem continuous_fin_cons_pair {d : ℕ} :
    Continuous (fun z : ℝ × (Fin d → ℝ) => @Fin.cons d (fun _ => ℝ) z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : ℝ × _ → ℝ))
  · simpa only [Fin.cons_succ,Function.comp_def] using
      (continuous_apply j).comp continuous_snd

private theorem fin_cons_mem_box {d : ℕ} (J : Fin (d + 1) → Set ℝ) (s : ℝ) (x : Fin d → ℝ)
    (hs : s ∈ J 0) (hx : x ∈ Set.pi univ fun j => J j.succ) :
    Fin.cons s x ∈ Set.pi univ J := by
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hs
  · simpa only [Fin.cons_succ] using hx j (mem_univ j)

set_option maxHeartbeats 2200000 in
-- Genuine product Lebesgue measures are retained through each finite coordinate slice.
/-- The original restricted product coordinate measure of a real analytic zero set is zero
if the analytic function takes a nonzero value in its connected open coordinate box. -/
theorem real_analytic_box_ae_ne_zero (d : ℕ) (J : Fin d → Set ℝ)
    (hOpen : ∀ i, IsOpen (J i)) (hConn : ∀ i, IsPreconnected (J i))
    (f : (Fin d → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ f (Set.pi univ J))
    (hNonzero : ∃ x ∈ Set.pi univ J, f x ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (J i)),
      x ∈ Set.pi univ J ∧ f x ≠ 0 := by
  induction d with
  | zero =>
    obtain ⟨x,hx,hX⟩ := hNonzero
    apply Eventually.of_forall
    intro y
    rw [Subsingleton.elim y x]
    exact ⟨hx,hX⟩
  | succ d ih =>
    obtain ⟨w,hw,hW⟩ := hNonzero
    let s := w 0
    let T (j : Fin d) := J j.succ
    let B := Set.pi univ J
    let V := Set.pi univ T
    let μ := (volume : Measure ℝ).restrict (J 0)
    let ν := Measure.pi (fun i => (volume : Measure ℝ).restrict (T i))
    have hs : s ∈ J 0 := hw 0 (mem_univ 0)
    have hwT : Fin.tail w ∈ V := fun j _ => hw j.succ (mem_univ j.succ)
    have hLower : AnalyticOnNhd ℝ (fun y => f (Fin.cons s y)) V := by
      intro y hy
      exact (hf _ (fin_cons_mem_box J s y hs hy)).comp (analytic_const_fin_cons s y)
    have hLowerAe : ∀ᵐ y ∂ν, y ∈ V ∧ f (Fin.cons s y) ≠ 0 :=
      ih T (fun i => hOpen i.succ) (fun i => hConn i.succ) _ hLower
        ⟨Fin.tail w,hwT,by simpa only [s,Fin.cons_self_tail] using hW⟩
    have hSliced : ∀ᵐ y ∂ν, ∀ᵐ t ∂μ, Fin.cons t y ∈ B ∧ f (Fin.cons t y) ≠ 0 := by
      filter_upwards [hLowerAe] with y hy
      have hSlice : AnalyticOnNhd ℝ (fun t => f (Fin.cons t y)) (J 0) := by
        intro t ht
        have h := (hf _ (fin_cons_mem_box J t y ht hy.1)).comp
          (f := fun r : ℝ => @Fin.cons d (fun _ => ℝ) r y) (x := t)
          (analytic_fin_cons_const t y)
        have he : (fun r : ℝ => f (Fin.cons r y)) =
            f ∘ (fun r : ℝ => @Fin.cons d (fun _ => ℝ) r y) := by
          funext r
          rfl
        rw [he]
        exact h
      have hGood := real_analytic_interval_ae_ne_zero (J 0) (hOpen 0).measurableSet
        (hConn 0) _ hSlice ⟨s,hs,hy.2⟩
      filter_upwards [hGood,ae_restrict_mem (μ := volume) (hOpen 0).measurableSet] with t ht hMem
      exact ⟨fin_cons_mem_box J t y hMem hy.1,ht⟩
    have hB : IsOpen B := isOpen_set_pi finite_univ (fun i _ => hOpen i)
    have hGood : IsOpen {x | x ∈ B ∧ f x ≠ 0} := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact inter_mem (hB.mem_nhds hx.1)
        ((hf x hx.1).continuousAt (isOpen_ne.mem_nhds hx.2))
    have hMeas : MeasurableSet {z : ℝ × (Fin d → ℝ) |
        Fin.cons z.1 z.2 ∈ B ∧ f (Fin.cons z.1 z.2) ≠ 0} :=
      continuous_fin_cons_pair.measurable hGood.measurableSet
    have hProd : ∀ᵐ z ∂μ.prod ν, Fin.cons z.1 z.2 ∈ B ∧ f (Fin.cons z.1 z.2) ≠ 0 :=
      (ae_prod_iff_ae_ae hMeas).mpr ((ae_ae_comm hMeas).mpr hSliced)
    have hMp := measurePreserving_piFinSuccAbove
      (fun i => (volume : Measure ℝ).restrict (J i)) 0
    have hPull := hMp.quasiMeasurePreserving.ae hProd
    filter_upwards [hPull] with x hx
    change Fin.cons (x 0) (Fin.tail x) ∈ B ∧ f (Fin.cons (x 0) (Fin.tail x)) ≠ 0 at hx
    simpa only [Fin.cons_self_tail] using hx

end WP.V5.Brownian.BC
