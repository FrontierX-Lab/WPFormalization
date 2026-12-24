import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville

/-! Matching jump differences glue to a common local analytic function. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma tendsto_ofReal_punctured (x : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact fun he => hs (mem_singleton_iff.mpr (ofReal_injective (mem_singleton_iff.mp he)))

/-- If two analytic branches have the same trace on a real neighborhood, their germs agree. -/
theorem analytic_germs_eq_of_real_trace {p m : ℂ → E} {x : ℝ}
    (hp : AnalyticAt ℂ p (x : ℂ)) (hm : AnalyticAt ℂ m (x : ℂ))
    (hTrace : ∀ᶠ t in 𝓝 x, p ((t : ℝ) : ℂ) = m (t : ℂ)) :
    p =ᶠ[𝓝 (x : ℂ)] m :=
  (hp.frequently_eq_iff_eventually_eq hm).mp <|
    (tendsto_ofReal_punctured x).frequently
      ((hTrace.filter_mono nhdsWithin_le_nhds).frequently)

/-- Subtracting matching analytic jumps gives a holomorphic germ across the straightened arc. -/
theorem analytic_contour_subtraction_germ {f A B P Q : ℂ → E} {x : ℝ}
    (hA : AnalyticAt ℂ A (x : ℂ)) (hB : AnalyticAt ℂ B (x : ℂ))
    (hP : AnalyticAt ℂ P (x : ℂ)) (hQ : AnalyticAt ℂ Q (x : ℂ))
    (hTrace : ∀ᶠ t in 𝓝 x, A ((t : ℝ) : ℂ) - B (t : ℂ) = P (t : ℂ) - Q (t : ℂ))
    (hSide : ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → f z = A z - P z) ∧ (z.im < 0 → f z = B z - Q z)) :
    ∃ F : ℂ → E, AnalyticAt ℂ F (x : ℂ) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → f z = F z) := by
  have hEq : (fun z => A z - P z) =ᶠ[𝓝 (x : ℂ)] (fun z => B z - Q z) := by
    apply analytic_germs_eq_of_real_trace (hA.sub hP) (hB.sub hQ)
    filter_upwards [hTrace] with t ht
    apply sub_eq_sub_iff_add_eq_add.mp at ht
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using ht)
  refine ⟨fun z => A z - P z, hA.sub hP, ?_⟩
  filter_upwards [hEq, hSide] with z hz hs hIm
  rcases lt_or_gt_of_ne hIm with hn | hp
  · exact (hs.2 hn).trans hz.symm
  · exact hs.1 hp

/-- A bounded entire remainder vanishes if it tends to zero along the original reference filter. -/
theorem eq_zero_of_bounded_entire_tendsto {F : ℂ → E} (hA : Differentiable ℂ F)
    (hB : Bornology.IsBounded (range F)) {l : Filter ℂ} [l.NeBot]
    (hL : Tendsto F l (𝓝 0)) :
    F = 0 := by
  obtain ⟨c, hc⟩ := hA.exists_const_forall_eq_of_bounded hB
  have hC : F = fun _ => c := funext hc
  have hZ : c = 0 := by
    rw [hC] at hL
    exact tendsto_nhds_unique tendsto_const_nhds hL
  rw [hC, hZ]
  rfl

end WP.Analysis
