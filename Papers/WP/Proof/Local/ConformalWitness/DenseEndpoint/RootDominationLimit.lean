import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! The passage from the simultaneous old- and new-area root law limits
in (N.5) to absolute continuity of the old-rooted limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

/-- The error in (N.5) can vanish even as its domination coefficient
grows. Simultaneous weak limits then retain absolute continuity of the
original-area root law relative to the modified-area root law. -/
theorem old_root_limit_absolutelyContinuous_of_root_domination
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (newLaw oldLaw : ℕ → ProbabilityMeasure X) (newLimit oldLimit : ProbabilityMeasure X)
    [(newLimit : Measure X).OuterRegular] [(oldLimit : Measure X).InnerRegular]
    (hNew : Tendsto newLaw atTop (𝓝 newLimit))
    (hOld : Tendsto oldLaw atTop (𝓝 oldLimit))
    (coefficient error : ℕ → ℝ≥0∞) (hCoefficient : ∀ τ, coefficient τ ≠ ⊤)
    (hError : Tendsto error atTop (𝓝 0))
    (hDomination : ∀ τ, ∀ᶠ n in atTop, ∀ U : Set X, IsOpen U →
      (oldLaw n : Measure X) U ≤ coefficient τ * (newLaw n : Measure X) U + error τ) :
    (oldLimit : Measure X) ≪ (newLimit : Measure X) := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hNull
  rw [hS.measure_eq_iSup_isCompact (oldLimit : Measure X)]
  apply le_antisymm _ bot_le
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  have hZero : (newLimit : Measure X) K = 0 := measure_mono_null hKS hNull
  by_contra! hPos
  let a := (oldLimit : Measure X) K / 2
  have ha : 0 < a := ENNReal.half_pos hPos.ne'
  obtain ⟨τ,hτ⟩ := (hError.eventually (isOpen_Iio.mem_nhds ha)).exists
  obtain ⟨δ,hδ,hChoose⟩ := ENNReal.exists_pos_mul_lt (hCoefficient τ) ha.ne'
  obtain ⟨U,hKU,hU,hSmall⟩ := K.exists_isOpen_lt_of_lt δ
    (show (newLimit : Measure X) K < δ by rwa [hZero])
  obtain ⟨V,hV,hKV,hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  have hLimSup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hNew
    (F_closed := isClosed_closure (s := V))
  have hEv : ∀ᶠ n in atTop, (newLaw n : Measure X) (closure V) < δ :=
    eventually_lt_of_limsup_lt
      (hLimSup.trans_lt ((measure_mono hVU).trans_lt hSmall))
  have hBound : ∀ᶠ n in atTop, (oldLaw n : Measure X) V ≤ coefficient τ * δ + error τ := by
    filter_upwards [hEv,hDomination τ] with n hn hd
    apply (hd V hV).trans
    gcongr
    exact (measure_mono subset_closure).trans hn.le
  have hLimInf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hOld hV
  have hKBound : (oldLimit : Measure X) K ≤ coefficient τ * δ + error τ :=
    (measure_mono hKV).trans (hLimInf.trans (liminf_le_of_frequently_le hBound.frequently))
  have hStrict : coefficient τ * δ + error τ < a + a :=
    ENNReal.add_lt_add (by simpa only [mul_comm] using hChoose) hτ
  exact (hStrict.not_ge) ((ENNReal.add_halves _).le.trans hKBound)

end WP.V5.Local.ConformalWitness.DenseEndpoint
