import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Radial contractions preserve the angular measure and uniformly bound pullbacks on the cell. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def cylinderRadialCompression (c s : ℝ) (p : Plane) : Plane :=
  (s * p.1 + (1 - s) * c, p.2)

theorem contDiff_cylinderRadialCompression (c s : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (cylinderRadialCompression c s) :=
  (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk contDiff_snd)

theorem hasFDerivAt_cylinderRadialCompression (c s : ℝ) (p : Plane) :
    HasFDerivAt (cylinderRadialCompression c s)
      ((s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  let L : Plane →L[ℝ] Plane :=
    (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfun : cylinderRadialCompression c s = fun q => L q + ((1 - s) * c, 0) := by
    funext q
    simp [cylinderRadialCompression, L]
  rw [hfun]
  exact L.hasFDerivAt.add_const _

theorem cylinderRadialCompression_mem_cell {lo hi c s : ℝ}
    (hc : c ∈ Ioo lo hi) (hs : s ∈ Icc (0 : ℝ) 1) {p : Plane}
    (hp : p ∈ cylinderCell lo hi) : cylinderRadialCompression c s p ∈ cylinderCell lo hi := by
  refine ⟨⟨?_, ?_⟩, hp.2⟩
  · change lo < s * p.1 + (1 - s) * c
    rcases eq_or_lt_of_le hs.1 with rfl | hs₀
    · simpa using hc.1
    · nlinarith only [mul_pos hs₀ (sub_pos.mpr hp.1.1),
        mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hc.1.le)]
  · change s * p.1 + (1 - s) * c < hi
    rcases eq_or_lt_of_le hs.1 with rfl | hs₀
    · simpa using hc.2
    · nlinarith only [mul_pos hs₀ (sub_pos.mpr hp.1.2),
        mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hc.2.le)]

private theorem map_volume_cylinderRadialCompression (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Measure.map (cylinderRadialCompression c s) volume = ENNReal.ofReal s⁻¹ • volume := by
  let A (r : ℝ) := r + (1 - s) * c
  let M (r : ℝ) := s * r
  have hA : Measurable A := measurable_id.add_const _
  have hM : Measurable M := measurable_const_mul s
  have hMapA : Measure.map A volume = volume :=
    (measurePreserving_add_right volume ((1 - s) * c)).map_eq
  have h1 : Measure.map (A ∘ M) volume = ENNReal.ofReal s⁻¹ • volume := by
    rw [← Measure.map_map hA hM, show Measure.map M volume = _ from
      (Real.map_volume_mul_left hs.ne').trans (by rw [abs_of_nonneg (inv_nonneg.mpr hs.le)])]
    rw [Measure.map_smul _ hA.aemeasurable, hMapA]
  have hp : cylinderRadialCompression c s = Prod.map (A ∘ M) id := rfl
  rw [hp, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (hA.comp hM) measurable_id,
    Measure.map_id, h1, Measure.prod_smul_left]

theorem map_cylinderMeasure_radialCompression_le {lo hi c s : ℝ} (hc : c ∈ Ioo lo hi)
    (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    Measure.map (cylinderRadialCompression c s) (cylinderMeasure lo hi) ≤
      (2 : ℝ≥0∞) • cylinderMeasure lo hi := by
  let A := cylinderRadialCompression c s
  let K := cylinderCell lo hi
  have hs₀ : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hA := (contDiff_cylinderRadialCompression c s 1).continuous.measurable
  have hK : MeasurableSet K := measurableSet_Ioo.prod measurableSet_Icc
  have hSub : K ⊆ A ⁻¹' K := fun _ hp =>
    cylinderRadialCompression_mem_cell hc ⟨hs₀.le, hs.2⟩ hp
  have hInside : (Measure.map A (volume.restrict K)).restrict K =
      Measure.map A (volume.restrict K) := by
    rw [Measure.restrict_map hA hK, Measure.restrict_restrict (hA hK),
      inter_eq_right.2 hSub]
  change Measure.map A (volume.restrict K) ≤ (2 : ℝ≥0∞) • volume.restrict K
  rw [← hInside, ← Measure.restrict_smul]
  apply Measure.restrict_mono Subset.rfl
  calc
    _ ≤ Measure.map A volume := Measure.map_mono Measure.restrict_le_self hA
    _ = ENNReal.ofReal s⁻¹ • volume := map_volume_cylinderRadialCompression c hs₀
    _ ≤ (2 : ℝ≥0∞) • volume := by
      have hInv : s⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hs₀]
        linarith only [hs.1]
      have hInv' : ENNReal.ofReal s⁻¹ ≤ (2 : ℝ≥0∞) := by
        simpa using ENNReal.ofReal_le_ofReal hInv
      intro E
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hInv' (by positivity)

theorem memLp_cylinderRadialCompression {lo hi c s : ℝ} (hc : c ∈ Ioo lo hi)
    (hs : s ∈ Icc (1 / 2 : ℝ) 1) {f : Plane → ℂ}
    (hf : MemLp f 2 (cylinderMeasure lo hi)) :
    MemLp (f ∘ cylinderRadialCompression c s) 2 (cylinderMeasure lo hi) := by
  have hA := (contDiff_cylinderRadialCompression c s 1).continuous.measurable
  have h := hf.of_measure_le_smul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (map_cylinderMeasure_radialCompression_le hc hs)
  exact h.comp_of_map hA.aemeasurable

theorem eLpNorm_cylinderRadialCompression_le {lo hi c s : ℝ} (hc : c ∈ Ioo lo hi)
    (hs : s ∈ Icc (1 / 2 : ℝ) 1) {f : Plane → ℂ}
    (hf : MemLp f 2 (cylinderMeasure lo hi)) :
    eLpNorm (f ∘ cylinderRadialCompression c s) 2 (cylinderMeasure lo hi) ≤
      2 * eLpNorm f 2 (cylinderMeasure lo hi) := by
  have hA := (contDiff_cylinderRadialCompression c s 1).continuous.measurable
  have hmap := map_cylinderMeasure_radialCompression_le hc hs
  have hfp := hf.of_measure_le_smul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmap
  rw [← eLpNorm_map_measure hfp.aestronglyMeasurable hA.aemeasurable]
  refine (eLpNorm_le_of_measure_le_smul hmap).trans ?_
  rw [smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := ENNReal.rpow_one _

private theorem continuous_cell_memLp {lo hi : ℝ} {f : Plane → ℂ} (hf : Continuous f) :
    MemLp f 2 (cylinderMeasure lo hi) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)

private theorem cylinderCell_measure_lt_top (lo hi : ℝ) : volume (cylinderCell lo hi) < ⊤ :=
  (measure_mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).trans_lt
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)

theorem tendsto_eLpNorm_two_of_squared_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℂ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have heq (n : ℕ) : eLpNorm (f n) 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f n x‖ ^ 2 ∂μ)) := by
    rw [← ofReal_lpNorm (hf n),
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hf n).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
  simpa only [heq, Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp ((Real.continuous_sqrt.tendsto 0).comp h)

private theorem tendsto_eLpNorm_compress_continuous {lo hi c : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 1)) {g : Plane → ℂ} (hg : Continuous g) (hgk : HasCompactSupport g) :
    Tendsto (fun n => eLpNorm (g ∘ cylinderRadialCompression c (s n) - g) 2 (cylinderMeasure lo hi))
      atTop (𝓝 0) := by
  let μ := cylinderMeasure lo hi
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ cylinderMeasure
    rw [Measure.restrict_apply_univ]
    exact cylinderCell_measure_lt_top lo hi⟩
  let D (n : ℕ) (p : Plane) := g (cylinderRadialCompression c (s n) p) - g p
  have hD (n : ℕ) : Continuous (D n) :=
    (hg.comp (contDiff_cylinderRadialCompression c (s n) 1).continuous).sub hg
  change Tendsto (fun n => eLpNorm (D n) 2 μ) atTop (𝓝 0)
  refine tendsto_eLpNorm_two_of_squared_error (μ := μ) (f := D)
    (fun n => continuous_cell_memLp (lo := lo) (hi := hi) (hD n)) ?_
  obtain ⟨M, hM⟩ := hgk.exists_bound_of_continuous hg
  rw [← show (∫ _ : Plane, (0 : ℝ) ∂μ) = 0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Plane => (2 * M) ^ 2)
  · exact Eventually.of_forall fun n => (hD n).norm.pow 2 |>.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hN : ‖D n p‖ ≤ 2 * M := by
      unfold D
      linarith only [norm_sub_le (g (cylinderRadialCompression c (s n) p)) (g p),
        hM (cylinderRadialCompression c (s n) p), hM p]
    exact pow_le_pow_left₀ (norm_nonneg _) hN 2
  · exact integrable_const _
  · filter_upwards with p
    have hA : Tendsto (fun n => cylinderRadialCompression c (s n) p) atTop (𝓝 p) := by
      have hcont : Continuous (fun r : ℝ => cylinderRadialCompression c r p) := by
        unfold cylinderRadialCompression
        fun_prop
      simpa [cylinderRadialCompression, Function.comp_def] using (hcont.tendsto 1).comp hs
    have hG := (hg.tendsto p).comp hA
    simpa only [D, Function.comp_def, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((hG.sub_const (g p)).norm.pow 2)

set_option maxHeartbeats 5000000 in
/-- These uniformly bounded pullbacks converge strongly to the identity on the cell. -/
theorem tendsto_eLpNorm_cylinderRadialCompression {lo hi c : ℝ} (hc : c ∈ Ioo lo hi)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1)) (hsI : ∀ n, s n ∈ Icc (1 / 2 : ℝ) 1)
    {f : Plane → ℂ} (hf : MemLp f 2 (cylinderMeasure lo hi)) :
    Tendsto (fun n => eLpNorm (f ∘ cylinderRadialCompression c (s n) - f) 2 (cylinderMeasure lo hi))
      atTop (𝓝 0) := by
  let μ := cylinderMeasure lo hi
  letI : μ.Regular := Measure.Regular.restrict_of_measure_ne_top (cylinderCell_measure_lt_top lo hi).ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let a := min ε 1
  have ha : 0 < a := lt_min hε (by norm_num)
  have hafin : a < ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top
  let δ := a.toReal / 8
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos ha.ne' hafin.ne) (by norm_num)
  let b := ENNReal.ofReal δ
  have hb : 0 < b := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨g, hgk, hfg, hg, hglp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hb.ne'
  have hG := tendsto_eLpNorm_compress_continuous (lo := lo) (hi := hi) (c := c) hs hg hgk
  filter_upwards [hG.eventually (gt_mem_nhds hb)] with n hn
  let A := cylinderRadialCompression c (s n)
  have hEq : f ∘ A - f = ((f - g) ∘ A + (g ∘ A - g)) + (g - f) := by
    funext p
    simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply]
    abel
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hClose : eLpNorm (f - g) 2 μ ≤ b := hfg
  have hBack : eLpNorm (g - f) 2 μ ≤ b := by
    rw [eLpNorm_sub_comm g f 2 μ]
    exact hClose
  have hCompression : eLpNorm ((f - g) ∘ A) 2 μ ≤ 2 * eLpNorm (f - g) 2 μ :=
    eLpNorm_cylinderRadialCompression_le hc (hsI n) (hf.sub hglp)
  have hCompression' : eLpNorm ((f - g) ∘ A) 2 μ ≤ 2 * b :=
    hCompression.trans (mul_le_mul_of_nonneg_left hClose (by positivity))
  have hMiddle : eLpNorm (g ∘ A - g) 2 μ ≤ b := hn.le
  have hTriangle₁ := eLpNorm_add_le (μ := μ) (f := (f - g) ∘ A) (g := g ∘ A - g) hp
  have hTriangle₂ := eLpNorm_add_le (μ := μ) (f := (f - g) ∘ A + (g ∘ A - g))
    (g := g - f) hp
  rw [hEq]
  calc
    _ ≤ eLpNorm ((f - g) ∘ A + (g ∘ A - g)) 2 μ + eLpNorm (g - f) 2 μ := hTriangle₂
    _ ≤ eLpNorm ((f - g) ∘ A) 2 μ + eLpNorm (g ∘ A - g) 2 μ + eLpNorm (g - f) 2 μ :=
      add_le_add_left hTriangle₁ _
    _ ≤ 2 * b + b + b := add_le_add (add_le_add hCompression' hMiddle) hBack
    _ ≤ ε := by
      calc
        _ = ENNReal.ofReal (2 * δ + δ + δ) := by
          rw [ENNReal.ofReal_add (by positivity) hδ.le, ENNReal.ofReal_add (by positivity) hδ.le,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num [b]
        _ ≤ ENNReal.ofReal a.toReal := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [δ]
          linarith only [ENNReal.toReal_pos ha.ne' hafin.ne]
        _ = a := ENNReal.ofReal_toReal hafin.ne
        _ ≤ ε := min_le_left _ _

end WP.V5.Stage1.FermiCollar
