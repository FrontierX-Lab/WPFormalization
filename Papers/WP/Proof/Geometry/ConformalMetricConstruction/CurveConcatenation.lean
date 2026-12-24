import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveReparametrization
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Length additivity under concatenation and the triangle inequality for the path infimum. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
private theorem isC1Curve_of_germs {γ : ℝ → M}
    (h : ∀ t, ∃ b : ℝ → M, IsC1Curve A b ∧ γ =ᶠ[𝓝 t] b) : IsC1Curve A γ := by
  refine ⟨continuous_iff_continuousAt.2 (fun t ↦ ?_), ?_⟩
  · obtain ⟨b, hb, hEq⟩ := h t
    exact hb.1.continuousAt.congr_of_eventuallyEq hEq
  · intro i t ht
    obtain ⟨b, hb, hEq⟩ := h t
    have hOpen := (A.chart i).open_source.preimage hb.1
    have hBt : b t ∈ (A.chart i).source := hEq.eq_of_nhds ▸ ht
    exact (((hb.2 i) t hBt).contDiffAt (hOpen.mem_nhds hBt)).congr_of_eventuallyEq
      (hEq.fun_comp (A.chart i)) |>.contDiffWithinAt

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
private theorem curveSpeed_eq_of_germ {g h : ℝ → M} {t : ℝ} (he : g =ᶠ[𝓝 t] h) :
    curveSpeed w g t = curveSpeed w h t := by
  let i := chartIndex A (h t)
  have ht : g t = h t := he.eq_of_nhds
  unfold curveSpeed
  rw [ht]
  change coordinateSpeed w i ((A.chart i) (h t)) (fderiv ℝ ((A.chart i) ∘ g) t 1) = _
  rw [(he.fun_comp (A.chart i)).fderiv_eq]

/-- Concatenate exact original global C¹ paths while retaining the actual
summed length. Flattening in time produces a common constant germ at the
join, and the original chart definitions check the resulting curve. -/
theorem exists_original_curve_concat {g h : ℝ → M} (hg : IsC1Curve A g) (hh : IsC1Curve A h)
    (hSeam : g 1 = h 0) :
    ∃ f : ℝ → M, IsC1Curve A f ∧ f 0 = g 0 ∧ f 1 = h 1 ∧
      curveLength w f = curveLength w g + curveLength w h := by
  classical
  obtain ⟨g₀, hg₀, hG0, hG1, hGL, _, hGright⟩ := exists_original_flat_curve w hg
  obtain ⟨h₀, hh₀, hH0, hH1, hHL, hHleft, _⟩ := exists_original_flat_curve w hh
  let L (t : ℝ) := g₀ (2 * t)
  let R (t : ℝ) := h₀ (2 * t - 1)
  let f (t : ℝ) := if t ≤ 1 / 2 then L t else R t
  let c := g 1
  have hLD : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * t) := contDiff_const.mul contDiff_id
  have hRD : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * t - 1) := hLD.sub contDiff_const
  have hLC : IsC1Curve A L := isC1Curve_comp_real hg₀ hLD
  have hRC : IsC1Curve A R := isC1Curve_comp_real hh₀ hRD
  have hLconst : L =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ c) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (3 / 8 : ℝ) < 1 / 2)] with t ht
    exact hGright (2 * t) (by linarith [show 3 / 8 < t from ht])
  have hRconst : R =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ c) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 5 / 8)] with t ht
    exact (hHleft (2 * t - 1) (by linarith [show t < 5 / 8 from ht])).trans hSeam.symm
  have hfGerm : f =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ c) := by
    filter_upwards [hLconst, hRconst] with t hlt hrt
    change (if t ≤ 1 / 2 then L t else R t) = c
    split
    · exact hlt
    · exact hrt
  have hfL {t : ℝ} (ht : t ≤ 1 / 2) : f =ᶠ[𝓝 t] L := by
    rcases lt_or_eq_of_le ht with hlt | he
    · filter_upwards [Iio_mem_nhds hlt] with s hs
      exact ite_eq_left (le_of_lt (show s < 1 / 2 from hs))
    · subst t
      exact hfGerm.trans hLconst.symm
  have hfR {t : ℝ} (ht : 1 / 2 ≤ t) : f =ᶠ[𝓝 t] R := by
    rcases lt_or_eq_of_le ht with hlt | he
    · filter_upwards [Ioi_mem_nhds hlt] with s hs
      exact ite_eq_right (not_le_of_gt (show 1 / 2 < s from hs))
    · subst t
      exact hfGerm.trans hRconst.symm
  have hf : IsC1Curve A f := isC1Curve_of_germs (fun t ↦ by
    rcases le_total t (1 / 2 : ℝ) with ht | ht
    · exact ⟨L, hLC, hfL ht⟩
    · exact ⟨R, hRC, hfR ht⟩)
  have hSpeed : Continuous (curveSpeed w f) := continuous_curveSpeed w hf
  have hLDeriv (t : ℝ) : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hRDeriv (t : ℝ) : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 t := (hLDeriv t).sub_const 1
  have hLi : (∫ t in (0 : ℝ)..(1 / 2), curveSpeed w f t) =
      ∫ t in (0 : ℝ)..1, curveSpeed w g₀ t := by
    calc
      _ = ∫ t in (0 : ℝ)..(1 / 2), (curveSpeed w g₀ ∘ fun s : ℝ ↦ 2 * s) t * 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [curveSpeed_eq_of_germ w (hfL ht.2)]
        change curveSpeed w (g₀ ∘ fun s : ℝ ↦ 2 * s) t = _
        rw [curveSpeed_comp_real w hg₀ (hLDeriv t)]
        simp [Function.comp_apply, mul_comm]
      _ = _ := by
        simpa using (intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1 / 2)
          (f := fun z : ℝ ↦ 2 * z) (fun t _ ↦ hLDeriv t) continuousOn_const
          (continuous_curveSpeed w hg₀))
  have hRi : (∫ t in (1 / 2 : ℝ)..1, curveSpeed w f t) =
      ∫ t in (0 : ℝ)..1, curveSpeed w h₀ t := by
    calc
      _ = ∫ t in (1 / 2 : ℝ)..1, (curveSpeed w h₀ ∘ fun s : ℝ ↦ 2 * s - 1) t * 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rw [curveSpeed_eq_of_germ w (hfR ht.1)]
        change curveSpeed w (h₀ ∘ fun s : ℝ ↦ 2 * s - 1) t = _
        rw [curveSpeed_comp_real w hh₀ (hRDeriv t)]
        simp [Function.comp_apply, mul_comm]
      _ = _ := by
        have hSub := intervalIntegral.integral_comp_mul_deriv (a := 1 / 2) (b := 1)
          (f := fun z : ℝ ↦ 2 * z - 1) (fun t _ ↦ hRDeriv t) continuousOn_const
          (continuous_curveSpeed w hh₀)
        have hStart : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        have hFinish : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        simpa only [hStart, hFinish] using hSub
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · simpa [f, L] using hG0
  · change (if (1 : ℝ) ≤ 1 / 2 then L 1 else R 1) = h 1
    rw [ite_eq_right (by norm_num)]
    change h₀ (2 * 1 - 1) = h 1
    convert hH1 using 1
    norm_num
  rw [← hGL, ← hHL, original_curveLength_eq_intervalIntegral w hf,
    ← intervalIntegral.integral_add_adjacent_intervals (hSpeed.intervalIntegrable 0 (1 / 2))
      (hSpeed.intervalIntegrable (1 / 2) 1), hLi, hRi,
    ENNReal.ofReal_add (intervalIntegral.integral_nonneg zero_le_one
      (fun t _ ↦ original_curveSpeed_nonnegative w g₀ t))
      (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ ↦ original_curveSpeed_nonnegative w h₀ t)),
    ← original_curveLength_eq_intervalIntegral w hg₀,
    ← original_curveLength_eq_intervalIntegral w hh₀]

/-- The exact original path infimum satisfies the triangle inequality on the
original carrier. Infinite distances are treated by the same extended
nonnegative order. -/
theorem original_intrinsicEDist_triangle (x y z : M) :
    intrinsicEDist w x z ≤ intrinsicEDist w x y + intrinsicEDist w y z := by
  let a := intrinsicEDist w x y
  let b := intrinsicEDist w y z
  change intrinsicEDist w x z ≤ a + b
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  have hT : Tendsto (fun ε : ℝ ↦ (a + ENNReal.ofReal ε) + (b + ENNReal.ofReal ε))
      (𝓝[>] 0) (𝓝 (a + b)) := by
    have hc : Continuous (fun ε : ℝ ↦ (a + ENNReal.ofReal ε) + (b + ENNReal.ofReal ε)) :=
      (continuous_const.add ENNReal.continuous_ofReal).add
        (continuous_const.add ENNReal.continuous_ofReal)
    have hCont := hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
    change Tendsto _ (𝓝[>] 0) (𝓝 ((a + ENNReal.ofReal 0) + (b + ENNReal.ofReal 0))) at hCont
    simpa only [ENNReal.ofReal_zero, add_zero] using hCont
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hA : intrinsicEDist w x y < a + ENNReal.ofReal ε := ENNReal.lt_add_right ha hε'.ne'
  have hB : intrinsicEDist w y z < b + ENNReal.ofReal ε := ENNReal.lt_add_right hb hε'.ne'
  simp only [intrinsicEDist, iInf_lt_iff] at hA hB
  obtain ⟨g, hg, hG0, hG1, hGL⟩ := hA
  obtain ⟨h, hh, hH0, hH1, hHL⟩ := hB
  obtain ⟨f, hf, hF0, hF1, hFL⟩ := exists_original_curve_concat w hg hh (hG1.trans hH0.symm)
  exact (intrinsicEDist_le_curveLength w hf (hF0.trans hG0) (hF1.trans hH1)).trans
    (hFL.trans_le (add_le_add hGL.le hHL.le))

end WP.V5.Geometry.ConformalNormal.MetricConstruction
