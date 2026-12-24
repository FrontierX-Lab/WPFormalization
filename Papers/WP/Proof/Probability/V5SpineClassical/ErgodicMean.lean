import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Mean convergence of the actual orbit averages via the Hilbert-space
ergodic theorem. The integrable case is reached by truncation. -/

noncomputable section

set_option maxHeartbeats 600000

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace WP.Probability.SpineClassical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → Ω}

private theorem integral_comp_preserving (hT : MeasurePreserving T μ μ)
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) :
    (∫ ω, Y (T ω) ∂μ) = ∫ ω, Y ω ∂μ := by
  have hm : AEStronglyMeasurable Y (μ.map T) := hT.map_eq.symm ▸ hY
  rw [← integral_map hT.measurable.aemeasurable hm, hT.map_eq]

private theorem birkhoffAverage_integrable (hT : MeasurePreserving T μ μ)
    {Y : Ω → ℝ} (hY : Integrable Y μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T Y n) μ := by
  have hs := integrable_finsetSum (Finset.range n) (f := fun i ω => Y ((T^[i]) ω))
    (fun i _ => (hT.iterate i).integrable_comp_of_integrable hY)
  change Integrable (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y ((T^[i]) ω)) μ
  exact hs.const_mul ((n : ℝ)⁻¹)

private theorem integral_birkhoffAverage (hT : MeasurePreserving T μ μ)
    {Y : Ω → ℝ} (hY : Integrable Y μ) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, birkhoffAverage ℝ T Y n ω ∂μ) = ∫ ω, Y ω ∂μ := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul]
  have hRows (i : ℕ) (_hi : i ∈ Finset.range n) : Integrable (fun ω => Y ((T^[i]) ω)) μ :=
    (hT.iterate i).integrable_comp_of_integrable hY
  rw [integral_finsetSum (Finset.range n) hRows]
  simp_rw [integral_comp_preserving (hT.iterate _) hY.aestronglyMeasurable]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

variable [IsProbabilityMeasure μ]

/-- Strong mean convergence for the literal square-integrable orbit
average. The limit is the original integral of the observable. -/
theorem integral_abs_birkhoffAverage_tendsto_zero_of_memLp (hT : Ergodic T μ)
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Tendsto (fun n => ∫ ω, |birkhoffAverage ℝ T Y n ω - ∫ x, Y x ∂μ| ∂μ)
      atTop (𝓝 0) := by
  let H := Lp ℝ 2 μ
  let hp := hT.toMeasurePreserving
  let F : H := hY.toLp Y
  let U : H →L[ℝ] H := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) T hp).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one (fun z => by
    change ‖Lp.compMeasurePreserving T hp z‖ ≤ 1 * ‖z‖
    rw [Lp.norm_compMeasurePreserving, one_mul])
  let Q := (U.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto F
  let G : H := Q
  let B (n : ℕ) := birkhoffAverage ℝ U id n F
  have hB : Tendsto B atTop (𝓝 G) := U.tendsto_birkhoffAverage_orthogonalProjection hU F
  have hFix : U G = G := Q.property
  have hComp : ⇑G ∘ T =ᵐ[μ] ⇑G := by
    have hh := Lp.coeFn_compMeasurePreserving G hp
    change ⇑(U G) =ᵐ[μ] ⇑G ∘ T at hh
    rw [hFix] at hh
    exact hh.symm
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable G) hComp
  have hIter (i : ℕ) : ⇑((U^[i]) F) =ᵐ[μ] Y ∘ (T^[i]) := by
    change ⇑(((Lp.compMeasurePreserving (E := ℝ) (p := 2) T hp)^[i]) F) =ᵐ[μ] _
    rw [Lp.compMeasurePreserving_iterate hp]
    exact (Lp.coeFn_compMeasurePreserving F (hp.iterate i)).trans
      ((hp.iterate i).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hY))
  have hRep (n : ℕ) : ⇑(B n) =ᵐ[μ] birkhoffAverage ℝ T Y n := by
    change ⇑((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U^[i] F) =ᵐ[μ] _
    have hEvery : ∀ᵐ ω ∂μ, ∀ i : ℕ, (U^[i] F) ω = Y ((T^[i]) ω) :=
      ae_all_iff.mpr hIter
    filter_upwards [Lp.coeFn_smul ((n : ℝ)⁻¹) (∑ i ∈ Finset.range n, U^[i] F),
      Lp.coeFn_finsetSum (Finset.range n) (fun i => U^[i] F), hEvery] with ω hm hs hi
    simp only [birkhoffAverage, birkhoffSum, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] at hm hs ⊢
    rw [hm, hs]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hi i)

  let error (n : ℕ) := ∫ ω, |birkhoffAverage ℝ T Y n ω - c| ∂μ
  have hBound (n : ℕ) : error n ≤ ‖B n - G‖ := by
    have he : (fun ω => ‖(B n - G) ω‖) =ᵐ[μ] fun ω => |birkhoffAverage ℝ T Y n ω - c| := by
      filter_upwards [Lp.coeFn_sub (B n) G, hRep n, hc] with ω hSub hn hG
      simp only [hSub, Real.norm_eq_abs, Pi.sub_apply, hn, hG, Function.const_apply]
    change (∫ ω, |birkhoffAverage ℝ T Y n ω - c| ∂μ) ≤ _
    rw [← integral_congr_ae he,
      integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable (B n - G)),
      ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (B n - G)), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hError : Tendsto error atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => integral_nonneg fun _ => abs_nonneg _) hBound
    have hConst : Tendsto (fun _ : ℕ => G) atTop (𝓝 G) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hB.sub hConst).norm
  have hcEq : (∫ ω, Y ω ∂μ) = c := by
    have hInt := hY.integrable (by norm_num)
    have hb : ∀ᶠ n : ℕ in atTop, |(∫ ω, Y ω ∂μ) - c| ≤ error n := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hConst : (∫ _ : Ω, c ∂μ) = c := by simp
      calc
        _ = |∫ ω, birkhoffAverage ℝ T Y n ω - c ∂μ| := by
          rw [integral_sub (birkhoffAverage_integrable hp hInt n) (integrable_const c),
            integral_birkhoffAverage hp hInt hn, hConst]
        _ ≤ _ := abs_integral_le_integral_abs
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hError hb
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  simpa only [hcEq] using hError

omit [IsProbabilityMeasure μ] in
private theorem integral_abs_difference_birkhoffAverage_le
    (hT : MeasurePreserving T μ μ) {Y Z : Ω → ℝ}
    (hY : Integrable Y μ) (hZ : Integrable Z μ) (n : ℕ) :
    (∫ ω, |birkhoffAverage ℝ T Y n ω - birkhoffAverage ℝ T Z n ω| ∂μ) ≤
      ∫ ω, |Y ω - Z ω| ∂μ := by
  cases n with
  | zero =>
    simp only [birkhoffAverage, birkhoffSum, Finset.range_zero, Finset.sum_empty, smul_zero,
      sub_self, abs_zero, integral_zero]
    exact integral_nonneg fun _ => abs_nonneg _
  | succ n =>
    let D (ω : Ω) := |Y ω - Z ω|
    have hD : Integrable D μ := (hY.sub hZ).abs
    rw [← integral_birkhoffAverage hT hD (Nat.succ_ne_zero n)]
    apply integral_mono ((birkhoffAverage_integrable hT hY _).sub
      (birkhoffAverage_integrable hT hZ _)).abs (birkhoffAverage_integrable hT hD _)
    intro ω
    simp only [Pi.sub_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The actual integrable nonnegative orbit average converges in mean.
Bounded truncations use the proved Hilbert-space result. -/
theorem integral_abs_birkhoffAverage_tendsto_zero (hT : Ergodic T μ)
    {Y : Ω → ℝ} (hMeas : Measurable Y) (hY : Integrable Y μ) (hNonneg : ∀ ω, 0 ≤ Y ω) :
    Tendsto (fun n => ∫ ω, |birkhoffAverage ℝ T Y n ω - ∫ x, Y x ∂μ| ∂μ)
      atTop (𝓝 0) := by
  let Z (b : ℕ) (ω : Ω) := min (Y ω) b
  have hZm (b : ℕ) : Measurable (Z b) := hMeas.min measurable_const
  have hZ2 (b : ℕ) : MemLp (Z b) 2 μ := by
    apply MemLp.of_bound (hZm b).aestronglyMeasurable (b : ℝ)
    filter_upwards with ω
    change ‖min (Y ω) (b : ℝ)‖ ≤ (b : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hNonneg ω) (Nat.cast_nonneg b))]
    exact min_le_right _ _
  let tail (b : ℕ) := ∫ ω, |Y ω - Z b ω| ∂μ
  have hTail : Tendsto tail atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun b ω => |Y ω - Z b ω|) (f := fun _ => (0 : ℝ)) Y
      (fun b => ((continuous_abs.measurable.comp (hMeas.sub (hZm b)))).aestronglyMeasurable) hY ?_ ?_
    · simpa only [tail, integral_zero] using h
    · intro b
      filter_upwards with ω
      have hd : 0 ≤ Y ω - Z b ω := sub_nonneg.mpr (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg hd]
      exact sub_le_self _ (le_min (hNonneg ω) (Nat.cast_nonneg b))
    · filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Y ω)] with b hb
      simp [Z, min_eq_left hb]
  let error (F : Ω → ℝ) (n : ℕ) := ∫ ω, |birkhoffAverage ℝ T F n ω - ∫ x, F x ∂μ| ∂μ
  have hErrorZ (b : ℕ) : Tendsto (error (Z b)) atTop (𝓝 0) :=
    integral_abs_birkhoffAverage_tendsto_zero_of_memLp hT (hZ2 b)
  have hBound (b n : ℕ) : error Y n ≤ 2 * tail b + error (Z b) n := by
    let AY := birkhoffAverage ℝ T Y n
    let AZ := birkhoffAverage ℝ T (Z b) n
    let y := ∫ ω, Y ω ∂μ
    let z := ∫ ω, Z b ω ∂μ
    have hZi := (hZ2 b).integrable (by norm_num)
    have hAY := birkhoffAverage_integrable hT.toMeasurePreserving hY n
    have hAZ := birkhoffAverage_integrable hT.toMeasurePreserving hZi n
    have hD : Integrable (fun ω => |AY ω - AZ ω|) μ := (hAY.sub hAZ).abs
    have hE : Integrable (fun ω => |AZ ω - z|) μ := (hAZ.sub (integrable_const z)).abs
    have hC : |z - y| ≤ tail b := by
      rw [abs_sub_comm, ← integral_sub hY hZi]
      exact abs_integral_le_integral_abs
    calc
      error Y n ≤ ∫ ω, |AY ω - AZ ω| + |AZ ω - z| + |z - y| ∂μ := by
        apply integral_mono (hAY.sub (integrable_const y)).abs
          ((hD.add hE).add (integrable_const _))
        intro ω
        change |AY ω - y| ≤ _
        calc
          _ = |(AY ω - AZ ω) + (AZ ω - z) + (z - y)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = (∫ ω, |AY ω - AZ ω| ∂μ) + error (Z b) n + |z - y| := by
        have hSum : (∫ ω, |AY ω - AZ ω| + |AZ ω - z| + |z - y| ∂μ) =
            (∫ ω, |AY ω - AZ ω| + |AZ ω - z| ∂μ) + ∫ _ : Ω, |z - y| ∂μ :=
          integral_add (hD.add hE) (integrable_const _)
        have hDE : (∫ ω, |AY ω - AZ ω| + |AZ ω - z| ∂μ) =
            (∫ ω, |AY ω - AZ ω| ∂μ) + ∫ ω, |AZ ω - z| ∂μ :=
          integral_add hD hE
        rw [hSum, hDE, integral_const, probReal_univ, one_smul]
      _ ≤ _ := by
        have h := integral_abs_difference_birkhoffAverage_le hT.toMeasurePreserving hY hZi n
        change (∫ ω, |AY ω - AZ ω| ∂μ) ≤ tail b at h
        linarith
  change Tendsto (error Y) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := (Metric.tendsto_nhds.mp hTail (ε/4) (by positivity)).exists
  have hb' : tail b < ε/4 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hb
  filter_upwards [Metric.tendsto_nhds.mp (hErrorZ b) (ε/2) (by positivity)] with n hn
  have hn' : error (Z b) n < ε/2 := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith [hBound b n]

/-- The original integer-time sum at a fixed real time, in the exact
normalization needed for the optional quadratic variation. -/
theorem scaled_birkhoffSum_tendstoInMeasure (hT : Ergodic T μ)
    {Y : Ω → ℝ} (hMeas : Measurable Y) (hY : Integrable Y μ) (hNonneg : ∀ ω, 0 ≤ Y ω)
    (t : ℝ) (ht : 0 ≤ t) :
    TendstoInMeasure μ (fun n ω =>
      birkhoffSum T Y ⌊((n+1 : ℕ) : ℝ) * t⌋₊ ω / ((n+1 : ℕ) : ℝ))
      atTop (fun _ => t * ∫ ω, Y ω ∂μ) := by
  obtain rfl | ht := eq_or_lt_of_le ht
  · intro ε hε
    simp [birkhoffSum, hε.not_ge]
  let r (n : ℕ) := ⌊((n+1 : ℕ) : ℝ) * t⌋₊
  let c (n : ℕ) := (r n : ℝ) / ((n+1 : ℕ) : ℝ)
  let A (n : ℕ) := birkhoffAverage ℝ T Y (r n)
  let M := ∫ ω, Y ω ∂μ
  have hr : Tendsto r atTop atTop := by
    simpa only [r, Function.comp_def, mul_comm] using
      (tendsto_nat_floor_mul_atTop t ht).comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto c atTop (𝓝 t) := by
    simpa only [c, r, Function.comp_def, mul_comm] using
      (tendsto_nat_floor_mul_div_atTop ht.le).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hIdentity (n : ℕ) (ω : Ω) :
      birkhoffSum T Y (r n) ω / ((n+1 : ℕ) : ℝ) = c n * A n ω := by
    simp only [c, A, birkhoffAverage, smul_eq_mul]
    by_cases hz : r n = 0
    · simp [hz, birkhoffSum]
    have hNe : (r n : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp
  change TendstoInMeasure μ (fun n ω => birkhoffSum T Y (r n) ω / ((n+1 : ℕ) : ℝ))
    atTop (fun _ => t*M)
  have hReindex : (fun n ω => birkhoffSum T Y (r n) ω / ((n+1 : ℕ) : ℝ)) =
      (fun n ω => c n * A n ω) := funext fun n => funext (hIdentity n)
  rw [hReindex]
  have hL1 (n : ℕ) : Integrable (A n) μ :=
    birkhoffAverage_integrable hT.toMeasurePreserving hY (r n)
  have hcNonneg (n : ℕ) : 0 ≤ c n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hNorm (n : ℕ) : ∫ ω, |c n * A n ω - t*M| ∂μ ≤
      c n * (∫ ω, |A n ω - M| ∂μ) + |c n - t| * |M| := by
    have hM : Integrable (fun ω => |A n ω - M|) μ := ((hL1 n).sub (integrable_const M)).abs
    calc
      _ ≤ ∫ ω, c n * |A n ω - M| + |c n - t| * |M| ∂μ := by
        apply integral_mono (((hL1 n).const_mul _).sub (integrable_const _)).abs
          ((hM.const_mul _).add (integrable_const _))
        intro ω
        change |c n * A n ω - t*M| ≤ _
        rw [show c n * A n ω - t*M = c n * (A n ω - M) + (c n-t)*M by ring]
        exact (abs_add_le _ _).trans_eq
          (by simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hcNonneg n)])
      _ = _ := by
        rw [integral_add (hM.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
  have hBound : Tendsto (fun n => c n * (∫ ω, |A n ω - M| ∂μ) + |c n - t| * |M|)
      atTop (𝓝 0) := by
    have hLeft := hc.mul ((integral_abs_birkhoffAverage_tendsto_zero hT hMeas hY hNonneg).comp hr)
    have ht₀ : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hRight := (hc.sub ht₀).abs.mul (tendsto_const_nhds (x := |M|))
    simpa only [M, A, Function.comp_def, mul_zero, sub_self, abs_zero, zero_mul, zero_add] using
      hLeft.add hRight
  have hAbs : Tendsto (fun n => ∫ ω, |c n * A n ω - t*M| ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
      (fun _ => integral_nonneg fun _ => abs_nonneg _) hNorm
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he (n : ℕ) : eLpNorm ((fun ω => c n * A n ω) - fun _ => t*M) 1 μ =
      ENNReal.ofReal (∫ ω, |c n * A n ω - t*M| ∂μ) := by
    have hi : Integrable ((fun ω => c n * A n ω) - fun _ => t*M) μ :=
      ((hL1 n).const_mul _).sub (integrable_const _)
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hAbs

end WP.Probability.SpineClassical
