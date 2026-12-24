import Papers.WP.Proof.Local.SamplingCounting.FiniteKernel

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
universe u v
variable {A : Type u} {X : Type v} [MeasurableSpace A] [MeasurableSpace X]

/-- Fixed countable measurable windows, each only POINTWISE finite, suffice
for s-finiteness. No global uniform counting bound is assumed. -/
theorem isSFiniteKernel_of_finiteCover (k : Kernel A X) (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : ⋃ n, U n = univ)
    (hfinite : ∀ a n, IsFiniteMeasure ((k a).restrict (U n))) : IsSFiniteKernel k := by
  have hD : ∀ n, MeasurableSet (disjointed U n) := MeasurableSet.disjointed hU
  have hS : ∀ n, IsSFiniteKernel (k.restrict (hD n)) := by
    intro n
    apply isSFiniteKernel_of_pointwiseFinite
    intro a
    constructor
    rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
    have hmass : k a (U n) < ∞ := by
      let := hfinite a n
      simpa only [Measure.restrict_apply_univ] using
        (measure_lt_top ((k a).restrict (U n)) univ)
    exact (measure_mono (disjointed_subset U n)).trans_lt hmass
  have he : k = Kernel.sum (fun n => k.restrict (hD n)) := by
    ext a s hs
    rw [Kernel.sum_apply' _ a hs]
    simp only [Kernel.restrict_apply]
    have hall : ⋃ n, disjointed U n = univ := by rw [iUnion_disjointed,hcover]
    calc
      k a s = ((k a).restrict (⋃ n, disjointed U n)) s := by rw [hall,Measure.restrict_univ]
      _ = _ := Measure.restrict_iUnion_apply (disjoint_disjointed U) hD hs
  rw [he]
  exact Kernel.isSFiniteKernel_sum (hκs := hS)

end WP.V5.Local.SamplingCounting
