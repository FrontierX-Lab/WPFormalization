import Papers.WP.Proof.Spectral.Cusps.ActualManyResidualWP
import Papers.WP.Proof.Local.CuspDominatedNonsimple.Subsequence

/-! The uniform original residual-count conclusion, including all fixed
genera and all varying genus sequences in the paper's range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.PreassignedCut
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.ShortCurves WP.V5.CuspDominatedNS WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (hSplit : SourcePositiveEigenspaceSplit W hG)

private theorem fast_cusp_ratio_of_linear_genus
    (a : ℝ) (ha : 0 < a) (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hBound : ∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) :
    Tendsto (fun i => (ns i : ℝ) / Real.sqrt (gs i : ℝ)) atTop atTop := by
  have hs : Tendsto (fun i => Real.sqrt (gs i : ℝ) / a) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)).atTop_div_const ha
  apply tendsto_atTop_mono' atTop _ hs
  filter_upwards [hBound,hg.eventually_ge_atTop 1] with i hBound hg₁
  have hpos : 0 < Real.sqrt (gs i : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hg₁)
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = (gs i : ℝ) / a := by
      rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt (by positivity)]
    _ ≤ ns i := (div_le_iff₀ ha).mpr (by linarith)

private theorem fast_cusp_ratio_extend
    (g n : ℕ → ℕ) (hg : StrictMono g)
    (hr : Tendsto (fun i => (n i : ℝ) / Real.sqrt (g i : ℝ)) atTop atTop) :
    Tendsto (fun i : ℕ => ((Function.extend g n id i : ℕ) : ℝ) / Real.sqrt (i : ℝ))
      atTop atTop := by
  have hb := fast_cusp_ratio_of_linear_genus 1 (by norm_num) id id tendsto_id
    (Eventually.of_forall (fun i => by simp))
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hr.eventually_ge_atTop c)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hb.eventually_ge_atTop c)
  filter_upwards [eventually_ge_atTop (max (g i) j)] with k hk
  by_cases hp : ∃ p, g p = k
  · obtain ⟨p,rfl⟩ := hp
    rw [hg.injective.extend_apply n id p]
    exact hi p (hg.le_iff_le.mp ((le_max_left _ _).trans hk))
  · rw [Function.extend_apply' n id k hp]
    exact hj k ((le_max_right _ _).trans hk)

include RG C in
/-- The original pants concentration in both fixed and diverging genus.
Any pointwise consequence of the actual pants count inherits the same
single positive coefficient throughout the full source range. -/
theorem wp_pants_lower_bound_all_genera
    (MI : MirzakhaniIntegration G H T) (L : ℝ) (hL : 0 < L) (hCollar : L < 2 * Real.arsinh 1)
    (Y : ∀ g n, G.Moduli g n (fun _ => 0) → ℝ)
    (hY : ∀ g n, WP.Stable g n → ∀ X, ((planarCuspCount T X 2 L - 1 : ℕ) : ℝ) ≤ Y g n X)
    (a : ℝ) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ gs ns : ℕ → ℕ, Tendsto ns atTop atTop →
      (∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) →
      Tendsto (fun i => (wpProbability G (gs i) (ns i)).real
        {X | d * (2 * (gs i : ℝ) + ns i - 2) ≤ Y (gs i) (ns i) X}) atTop (𝓝 1) := by
  classical
  obtain ⟨cFixed,hcFixed,hFixed⟩ := fixed_genus_pants_minus_one_probability P G H T C MI
    RG L hL hCollar
  obtain ⟨cGrow,hcGrow,g₀,hGrow⟩ := pants_intensity_per_complexity_lower a ha
  let d := min (cGrow * L^2 / 4) (cFixed / (2*a+1))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨d,hd,?_⟩
  intro gs ns hn hBound
  let prob (g n : ℕ) := (wpProbability G g n).real
    {X | d * (2*(g:ℝ)+n-2) ≤ Y g n X}
  change Tendsto (fun i => prob (gs i) (ns i)) atTop (𝓝 1)
  have hP : ∀ g n : ℕ, 3 ≤ n → IsProbabilityMeasure (wpProbability G g n) := by
    intro g n hn
    exact WP.V5.CoefficientsVolume.actual_wp_probability P G g n
      (by unfold WP.Stable; omega) (by omega)
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  rcases constant_subsequence_or_tendsto (fun i => gs (ψ i)) with ⟨g,φ,hφ,hconst⟩ | hg
  · refine ⟨φ,?_⟩
    let η := ψ ∘ φ
    have hη : Tendsto η atTop atTop := hψ.comp hφ
    have hnη := hn.comp hη
    have hκ := (hFixed g).comp hnη
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' hκ
      (tendsto_const_nhds (x := (1:ℝ))) (f := fun j => prob g (ns (η j))) ?_ ?_
    · apply h.congr'
      filter_upwards [] with i
      simp only [Function.comp_apply,η,hconst i]
    · filter_upwards [hnη.eventually_ge_atTop 3,hη.eventually hBound] with i hn' hA
      let n := ns (η i)
      change 3 ≤ n at hn'
      let : IsProbabilityMeasure (wpProbability G g n) := hP g n hn'
      have hs : WP.Stable g n := by unfold WP.Stable; omega
      have hG' : (g:ℝ) ≤ a*n := by
        change ((gs (ψ (φ i)) : ℕ) : ℝ) ≤ a*n at hA
        exact (hconst i) ▸ hA
      have hDen : 0 < 2*a+1 := by positivity
      have hdn : d * (2*a+1) ≤ cFixed := (le_div_iff₀ hDen).mp (min_le_right _ _)
      have hUse : d * (2*(g:ℝ)+n-2) ≤ cFixed*n := calc
        _ ≤ d*((2*a+1)*n) := mul_le_mul_of_nonneg_left (by nlinarith only [hG']) hd.le
        _ = (d*(2*a+1))*n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdn (by positivity)
      change (wpProbability G g n).real
        {X | cFixed*n ≤ ((planarCuspCount T X 2 L - 1 : ℕ) : ℝ)} ≤ (wpProbability G g n).real
        {X | d*(2*(g:ℝ)+n-2) ≤ Y g n X}
      apply measureReal_mono _ (measure_ne_top _ _)
      intro X hX
      exact hUse.trans (hX.trans (hY g n hs X))
    · filter_upwards [hnη.eventually_ge_atTop 3] with i hn'
      let : IsProbabilityMeasure (wpProbability G g (ns (η i))) := hP g _ hn'
      simpa only [prob,probReal_univ] using (measureReal_mono (subset_univ _) (by finiteness :
        wpProbability G g (ns (η i)) univ ≠ ⊤) : (wpProbability G g (ns (η i))).real _ ≤ _)
  · obtain ⟨φ,hφ,hφg⟩ := strictMono_subseq_of_tendsto_atTop hg
    refine ⟨φ,?_⟩
    let η := ψ ∘ φ
    have hη : Tendsto η atTop atTop := hψ.comp hφ.tendsto_atTop
    let g := gs ∘ η
    let n := ns ∘ η
    have hStrict : StrictMono g := hφg
    have hRatio := fast_cusp_ratio_of_linear_genus a ha g n hStrict.tendsto_atTop
      (hη.eventually hBound)
    let m := Function.extend g n id
    have hFast := fast_cusp_ratio_extend g n hStrict hRatio
    have hSel := (fixed_pants_minus_one_probability P G H T C MI m hFast L hL hCollar).comp
      hStrict.tendsto_atTop
    have hSel' : Tendsto (fun i => (wpProbability G (g i) (n i)).real
        {X | WP.pantsScale (g i) (n i)*L^2/4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ)})
        atTop (𝓝 1) := by
      apply hSel.congr'
      filter_upwards [] with i
      let F (a : ℕ) := (wpProbability G (g i) a).real
        {X | WP.pantsScale (g i) a * L^2/4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ)}
      change F (m (g i)) = F (n i)
      exact congrArg F (hStrict.injective.extend_apply n id i)
    have hnη := hn.comp hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hSel' tendsto_const_nhds ?_ ?_
    · filter_upwards [hnη.eventually_ge_atTop 3,hStrict.tendsto_atTop.eventually_ge_atTop g₀,
        hη.eventually hBound,hStrict.tendsto_atTop.eventually_ge_atTop 1] with i hn' hg' hBound' hg₁
      let : IsProbabilityMeasure (wpProbability G (g i) (n i)) := hP (g i) (n i) hn'
      let χ : ℝ := 2*(g i:ℝ)+n i-2
      have hχ : 0 < χ := by
        dsimp [χ]
        have hnR : (3:ℝ) ≤ n i := by exact_mod_cast hn'
        linarith [Nat.cast_nonneg (α := ℝ) (g i)]
      have hq : cGrow * χ ≤ WP.pantsScale (g i) (n i) :=
        (le_div_iff₀ hχ).mp (hGrow (g i) hg' (n i) hBound')
      have hUse : d * χ ≤ WP.pantsScale (g i) (n i)*L^2/4 := calc
        _ ≤ (cGrow*L^2/4)*χ := mul_le_mul_of_nonneg_right (min_le_left _ _) hχ.le
        _ = (cGrow*χ)*(L^2/4) := by ring
        _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hq (by positivity)
      apply measureReal_mono _ (by finiteness)
      intro X hX
      change WP.pantsScale (g i) (n i) * L^2 / 4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ) at hX
      rw [← original_planar_pants_count_eq_positive_genus T hg₁ X L] at hX
      have hStable : WP.Stable (g i) (n i) := by
        change 3 ≤ n i at hn'
        unfold WP.Stable
        omega
      exact hUse.trans (hX.trans (hY (g i) (n i) hStable X))
    · filter_upwards [hnη.eventually_ge_atTop 3] with i hn'
      let : IsProbabilityMeasure (wpProbability G (g i) (n i)) := hP _ _ hn'
      change prob (g i) (n i) ≤ 1
      unfold prob
      rw [← probReal_univ (μ := wpProbability G (g i) (n i))]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)

include RG C Cuts hSplit in
/-- The original (14.18), with a single positive coefficient for every
sequence of genera bounded linearly in the number of cusps. -/
theorem wp_many_small_residual_original_all_genera
    (MI : MirzakhaniIntegration G H T)
    (a : ℝ) (ha : 0 < a) (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    ∃ d : ℝ, 0 < d ∧ ∀ gs ns : ℕ → ℕ, Tendsto ns atTop atTop →
      (∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) →
      Tendsto (fun i => (wpProbability G (gs i) (ns i)).real
        {X | d * (2 * (gs i : ℝ) + ns i - 2) ≤
          sourceResidualPantsCount W hG (gs i) (ns i) X e}) atTop (𝓝 1) := by
  have hL := residual_lengthThreshold_positive_and_collar e he heq
  exact wp_pants_lower_bound_all_genera T RG C MI (residualLengthThreshold e) hL.1 hL.2
    (fun g n X => sourceResidualPantsCount W hG g n X e)
    (fun _ _ hs X =>
      original_planar_pants_count_le_source_residual T RG C AC Cuts W hG hSplit hs X e he heq)
    a ha

end WP.V5.Spectral.ShortPantsResidual
