import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalAbelGreenKernelContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact original signed negative Green matrices are continuous
over physical band lifts, with the same fixed model area measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelWaistBorel

/-- The actual regularized Green kernel in original lifts is jointly
continuous in both physical points and in the actual waist. -/
theorem continuous_actual_original_abel_green_in_moving_lifts
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    Continuous (fun p : ℝ≥0 × (ℍ × ℍ) =>
      let Γ := sourceGroup p.1
      let π := OrbitSurface.projection Γ
      orbitRegularizedGreenDifferenceKernel Γ P (π p.2.1) (π p.2.2)) := by
  intro P
  have hP : ContinuousOn P (Ici 0) := continuousOn_original_initial_green_abel_profile r w hr hw
  obtain ⟨U,hU,hT⟩ := free_hyperbolic_green_exp_bound r hr
  obtain ⟨V,hV,hT'⟩ := free_hyperbolic_green_exp_bound w hw
  have hLog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hDecay (d : ℝ) (hd : Real.log 4 ≤ d) :
      ‖P d‖ ≤ (U+V)*Real.exp (-min r w*d) := by
    have hpos := hLog.trans_le hd
    change ‖Function.update (fun t : ℝ => freeHyperbolicGreenProfile (r : ℂ) t -
      freeHyperbolicGreenProfile (w : ℂ) t) 0 _ d‖ ≤ _
    rw [Function.update_of_ne hpos.ne',add_mul]
    refine (norm_sub_le _ _).trans ((add_le_add (hT d hd) (hT' d hd)).trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left r w)) hpos.le)) hU)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right r w)) hpos.le)) hV)
  apply (continuous_marked_exponential_green_profile P hP (min r w) (Real.log 4)
    (U+V) (lt_min hr hw) hLog.le (add_nonneg hU hV) hDecay).congr
  intro p
  rw [orbit_regularized_green_difference_projection]
  exact (originalWordEquiv p.1).toEquiv.tsum_eq (fun j => P (dist p.2.1 (j • p.2.2)))

set_option maxHeartbeats 1300000 in
/-- Fixed integrable band profiles can be paired against the true
continuous original Green difference using the moving physical charts. -/
theorem continuous_actual_original_green_moving_band_pair
    {T X Y : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure X) (μ : Measure Y) [SigmaFinite ν] [SigmaFinite μ]
    (s : T → ℝ≥0) (hs : Continuous s) (x : T × X → ℍ) (y : T × Y → ℍ)
    (hx : Continuous x) (hy : Continuous y) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (f : X → ℂ) (g : Y → ℂ) (hf : Integrable f ν) (hg : Integrable g μ) :
    let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    Continuous (fun t : T =>
      let Γ := sourceGroup (s t)
      let π := OrbitSurface.projection Γ
      ∫ p : Y × X, conj (g p.1) *
        (orbitRegularizedGreenDifferenceKernel Γ P (π (y (t,p.1))) (π (x (t,p.2))) * f p.2)
          ∂μ.prod ν) := by
  intro P
  let K (t : T) (p : Y × X) :=
    let Γ := sourceGroup (s t)
    let π := OrbitSurface.projection Γ
    orbitRegularizedGreenDifferenceKernel Γ P (π (y (t,p.1))) (π (x (t,p.2)))
  let lift (p : T × (Y × X)) : ℝ≥0 × (ℍ × ℍ) :=
    (s p.1,y (p.1,p.2.1),x (p.1,p.2.2))
  have h₀ : Continuous (fun p : T × (Y × X) => (p.1,p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h₁ : Continuous (fun p : T × (Y × X) => (p.1,p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hLift : Continuous lift :=
    (hs.comp continuous_fst).prodMk ((hy.comp h₀).prodMk (hx.comp h₁))
  let G (p : ℝ≥0 × (ℍ × ℍ)) :=
    orbitRegularizedGreenDifferenceKernel (sourceGroup p.1) P
      (OrbitSurface.projection (sourceGroup p.1) p.2.1)
      (OrbitSurface.projection (sourceGroup p.1) p.2.2)
  have hG : Continuous G := continuous_actual_original_abel_green_in_moving_lifts r w hr hw
  have hK : Continuous (Function.uncurry K) := by
    have hEq : Function.uncurry K = G ∘ lift := by funext p; rfl
    rw [hEq]
    exact hG.comp hLift
  obtain ⟨M,hM⟩ := (isCompact_univ : IsCompact (univ : Set (T × (Y × X)))).bddAbove_image hK.norm.continuousOn
  have hB (t : T) (p : Y × X) : ‖K t p‖ ≤ max 0 M :=
    (hM ⟨(t,p),mem_univ _,rfl⟩).trans (le_max_right _ _)
  let D (p : Y × X) := max 0 M * (‖g p.1‖ * ‖f p.2‖)
  have hInt : Integrable D (μ.prod ν) := (hg.norm.mul_prod hf.norm).const_mul _
  let F (t : T) (p : Y × X) := conj (g p.1) * (K t p * f p.2)
  apply continuous_iff_continuousAt.mpr
  intro t
  change ContinuousAt (fun q : T => ∫ p, F q p ∂μ.prod ν) t
  apply continuousAt_of_dominated (bound := D)
  · filter_upwards with q
    exact (hg.aestronglyMeasurable.comp_fst (ν := ν)).star.mul
      (((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.comp_snd (μ := μ)))
  · filter_upwards with q
    exact ae_of_all _ (fun p => by
      dsimp only [F,D]
      rw [norm_mul,norm_mul,Complex.norm_conj,mul_left_comm (max 0 M)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB q p) (norm_nonneg _))
        (norm_nonneg _))
  · exact hInt
  · filter_upwards with p
    exact (continuous_const.mul ((hK.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const)).continuousAt

end WP.V5.Spectral.SchulzeExact
