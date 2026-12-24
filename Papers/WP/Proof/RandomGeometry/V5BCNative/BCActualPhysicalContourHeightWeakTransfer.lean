import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourHeightVisitTransfer
import Papers.WP.Proof.Probability.V5TruncatedDistanceStability.WeakStability
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Weak convergence on the unit contour clock gives a uniform modulus
in probability. This permits transport through the genuine physical visit grid. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common WP.Probability WP.Probability.TruncatedDistanceStability

local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

/-- A weakly convergent sequence of contour laws has small oscillation
on short intervals with high probability, uniformly in the time pair. -/
theorem weak_contour_uniform_modulus
    (P : ℕ → ProbabilityMeasure C(I, ℝ)) (Q : ProbabilityMeasure C(I, ℝ))
    (h : Tendsto P atTop (𝓝 Q)) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, (P n).toMeasure.real
      {f | ∃ s t : I, dist s t ≤ δ ∧ ε ≤ dist (f s) (f t)} < η := by
  obtain ⟨K, hK, hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := Q.toMeasure)) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hη))
  have hQ := hTail Q.toMeasure (by simp)
  let U := Metric.thickening (ε / 4) K
  have hOpen : IsOpen U := Metric.isOpen_thickening
  have hUK : Uᶜ ⊆ Kᶜ := compl_subset_compl.mpr
    (Metric.self_subset_thickening (by positivity) _)
  have hEventually : ∀ᶠ n in atTop, (P n).toMeasure Uᶜ < ENNReal.ofReal η := by
    refine eventually_lt_of_limsup_lt ?_ ?_
    · calc
        _ ≤ Q.toMeasure Uᶜ :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hOpen.isClosed_compl
        _ ≤ ENNReal.ofReal (η / 2) := (measure_mono hUK).trans hQ
        _ < ENNReal.ofReal η := ENNReal.ofReal_lt_ofReal_iff hη |>.mpr (half_lt_self hη)
    · refine ⟨1, ?_⟩
      exact eventually_map.mpr (Eventually.of_forall fun _ => prob_le_one)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (p : K × I) : ℝ := (p.1.val : C(I, ℝ)) p.2
  have hF : Continuous F := continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
  have hUniform : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.mp hUniform (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hEventually] with n hn
  have hBad : {f : C(I, ℝ) | ∃ s t : I, dist s t ≤ δ / 2 ∧ ε ≤ dist (f s) (f t)} ⊆ Uᶜ := by
    rintro f ⟨s, t, hst, hlarge⟩ hu
    obtain ⟨g, hg, hfg⟩ := Metric.mem_thickening_iff.mp hu
    let gK : K := ⟨g, hg⟩
    have hTime : dist (gK, s) (gK, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hst.trans_lt (half_lt_self hδ)
    have hMid : dist (g s) (g t) < ε / 2 := hosc hTime
    have hSup (u : I) : dist (f u) (g u) ≤ ε / 4 :=
      (ContinuousMap.dist_le (by positivity : 0 ≤ ε / 4)).mp hfg.le u
    have h₁ := dist_triangle (f s) (g s) (f t)
    have h₂ := dist_triangle (g s) (g t) (f t)
    rw [dist_comm (g t) (f t)] at h₂
    linarith [hSup s, hSup t]
  apply lt_of_le_of_lt (measureReal_mono hBad)
  rw [measureReal_def, ← ENNReal.toReal_ofReal hη.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn

/-- Clock and height errors on the true visit endpoint grid transfer a weak
limit to the actual finite contour under fixed-size probability laws. -/
theorem finiteNormalizedContourHeight_weak_of_physicalVisitEnd
    (μ : ℕ → ProbabilityMeasure FiniteTree) (size : ℕ → ℕ)
    (hSize : Tendsto size atTop atTop)
    (hExact : ∀ n, ∀ᵐ t ∂(μ n).toMeasure, t.1.numLeaves = size n)
    (A : ℕ → FiniteTree → C(I, ℝ))
    (hA : ∀ n, AEMeasurable (A n) (μ n).toMeasure)
    (Q : ProbabilityMeasure C(I, ℝ))
    (hWeak : Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 Q))
    (u : ∀ (_n : ℕ) (t : FiniteTree), Fin (finiteContourEdgeVisits t).length → I)
    (hEnd : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, (μ n).toMeasure.real
      {t | ∃ i, ε ≤ dist (finiteNormalizedContourHeight t (physicalVisitEndTime t i))
        (A n t (u n t i))} < η)
    (hClock : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, (μ n).toMeasure.real
      {t | ∃ i, ε ≤ dist (physicalVisitEndTime t i) (u n t i)} < η) :
    Tendsto (fun n => (μ n).map finiteNormalizedContourHeight)
      atTop (𝓝 Q) := by
  let Y (_ : ℕ) : FiniteTree → C(I, ℝ) := finiteNormalizedContourHeight
  have hY (n : ℕ) : AEMeasurable (Y n) (μ n).toMeasure :=
    measurable_finiteNormalizedContourHeight.aemeasurable
  have hL : Tendsto (fun n => ((4 * size n - 2 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hSize)
    filter_upwards [hSize.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    change (size n : ℝ) ≤ ((4 * size n - 2 : ℕ) : ℝ)
    exact_mod_cast (show size n ≤ 4 * size n - 2 by omega)
  have hMesh := tendsto_inv_atTop_zero.comp hL
  have hStep := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hSize)))
  have hClose (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
      ∀ᶠ n in atTop, (μ n).toMeasure.real {t | ε ≤ dist (Y n t) (A n t)} < η := by
    obtain ⟨δ, hδ, hOsc⟩ := weak_contour_uniform_modulus _ Q hWeak (ε / 4) (η / 4)
      (by positivity) (by positivity)
    let V : Set C(I, ℝ) := {f | ∃ s t : I, dist s t ≤ δ ∧ ε / 4 ≤ dist (f s) (f t)}
    filter_upwards [hOsc, hEnd (ε / 4) (η / 4) (by positivity) (by positivity),
      hClock (δ / 3) (η / 4) (by positivity) (by positivity),
      (tendsto_order.mp hMesh).2 (δ / 3) (by positivity),
      (tendsto_order.mp hStep).2 (ε / 4) (by positivity)] with n hObs hE hC hM hJ
    change (Real.sqrt ((size n : ℝ) + 1))⁻¹ < ε / 4 at hJ
    let M := (μ n).toMeasure
    let X : Set FiniteTree := {t | ∃ i, ε / 4 ≤ dist
      (finiteNormalizedContourHeight t (physicalVisitEndTime t i)) (A n t (u n t i))}
    let T : Set FiniteTree := {t | ∃ i, δ / 3 ≤ dist (physicalVisitEndTime t i) (u n t i)}
    let B := A n ⁻¹' V
    let S : Set FiniteTree := {t | t.1.numLeaves ≠ size n}
    have hS : M.real S = 0 := by rw [measureReal_def, ae_iff.mp (hExact n), ENNReal.toReal_zero]
    have hB : M.real B < η / 4 := by
      apply lt_of_le_of_lt _ hObs
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      exact Measure.le_map_apply (hA n) V
    have hIncl : {t | ε ≤ dist (Y n t) (A n t)} ⊆ (X ∪ T) ∪ (B ∪ S) := by
      intro t ht
      by_contra h
      simp only [mem_union, not_or] at h
      have hSize : t.1.numLeaves = size n := by simpa [S] using h.2.2
      have hEnv : ∀ s : I, dist (Y n t s) (A n t s) ≤ 3 * ε / 4 := by
        intro s
        obtain ⟨i, hi, hHeight⟩ := finiteNormalizedContourHeight_near_physicalVisitEnd t s
        have hEndClock : dist (physicalVisitEndTime t i) (u n t i) < δ / 3 :=
          lt_of_not_ge fun h' => h.1.2 ⟨i, h'⟩
        have hEndHeight : dist (Y n t (physicalVisitEndTime t i)) (A n t (u n t i)) < ε / 4 :=
          lt_of_not_ge fun h' => h.1.1 ⟨i, h'⟩
        rw [finiteContourEdgeVisits_length, hSize] at hi
        rw [hSize] at hHeight
        have hTime : dist (u n t i) s ≤ δ := by
          have hTi := dist_triangle s (physicalVisitEndTime t i) (u n t i)
          rw [dist_comm (u n t i) s]
          change ((4 * size n - 2 : ℕ) : ℝ)⁻¹ < δ / 3 at hM
          linarith
        have hOscHeight : dist (A n t (u n t i)) (A n t s) < ε / 4 :=
          lt_of_not_ge fun h' => h.2.1 ⟨u n t i, s, hTime, h'⟩
        change dist (Y n t s) (Y n t (physicalVisitEndTime t i)) ≤ _ at hHeight
        have hTri := dist_triangle (Y n t s) (Y n t (physicalVisitEndTime t i)) (A n t s)
        have hTri' := dist_triangle (Y n t (physicalVisitEndTime t i)) (A n t (u n t i)) (A n t s)
        linarith
      have hdist := (ContinuousMap.dist_le (show 0 ≤ 3 * ε / 4 by positivity)).mpr hEnv
      exact (not_le_of_gt (lt_of_le_of_lt hdist (by linarith))) ht
    have hb₁ := measureReal_union_le (μ := M) X T
    have hb₂ := measureReal_union_le (μ := M) B S
    have hb₃ := measureReal_union_le (μ := M) (X ∪ T) (B ∪ S)
    have hb₄ := measureReal_mono (μ := M) hIncl
    change M.real X < η / 4 at hE
    change M.real T < η / 4 at hC
    linarith
  let R (n : ℕ) (t : FiniteTree) : ℝ := min 1 (dist (Y n t) (A n t))
  have hR (n : ℕ) : Integrable (R n) (μ n).toMeasure := by
    apply Integrable.of_bound (aemeasurable_const.min ((hY n).dist (hA n))).aestronglyMeasurable 1
    exact ae_of_all _ fun t => by
      change ‖R n t‖ ≤ 1
      rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
  have hMean : Tendsto (fun n => ∫ t, R n t ∂(μ n).toMeasure) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hClose (ε / 3) (ε / 3) (by positivity) (by positivity)] with n hn
    let E : Set FiniteTree := {t | ε / 3 ≤ dist (Y n t) (A n t)}
    have hB : NullMeasurableSet E (μ n).toMeasure :=
      nullMeasurableSet_le aemeasurable_const ((hY n).dist (hA n))
    have hBound := integral_abs_le_of_small_exception (μ n).toMeasure (R n) (hR n) E
      hB 1 (ε / 3) (by positivity)
      (fun t => by
        rw [abs_of_nonneg (show 0 ≤ R n t from le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
      (fun t ht => by
        rw [abs_of_nonneg (show 0 ≤ R n t from le_min zero_le_one dist_nonneg)]
        exact (min_le_right _ _).trans (le_of_lt (lt_of_not_ge ht)))
    rw [Real.dist_eq, sub_zero]
    change (μ n).toMeasure.real E < ε / 3 at hn
    linarith
  have hQMap : Q.map id = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    simp
  have hLawA : LawConverges (fun n => (μ n).toMeasure) A Q.toMeasure id := by
    apply (lawConverges_iff_tendstoInDistribution _ A _ id hA aemeasurable_id).mpr
    refine ⟨hA, aemeasurable_id, ?_⟩
    change Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 (Q.map id))
    rwa [hQMap]
  have hLawY := lawConverges_of_expected_truncated_distance (fun n => (μ n).toMeasure) A Y
    Q.toMeasure id hA hY aemeasurable_id R hR
    (fun n t => by rw [dist_comm]) hMean hLawA
  have hDistribution :=
    (lawConverges_iff_tendstoInDistribution _ Y _ id hY aemeasurable_id).mp hLawY
  have h := hDistribution.tendsto
  change Tendsto (fun n => (μ n).map finiteNormalizedContourHeight)
    atTop (𝓝 (Q.map id)) at h
  rwa [hQMap] at h

end WP.V5.Brownian.BC
