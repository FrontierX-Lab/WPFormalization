import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbital
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbitalTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTime

/-! Uniform endpoint estimates for the actual limiting orbital density in (19.15). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology NNReal ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H Top) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include E hE S RH MI N in
/-- The literal orbital limit is nonnegative and has original square-root
bounds at both time endpoints, uniformly on compact density intervals. -/
theorem wp_orbital_heat_limit_uniform_endpoints (a₀ : ℝ) (ha₀ : 0 ≤ a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Icc (0:ℝ) a₀,
      (∀ t : ℝ, 0 < t → 0 ≤ wpOrbitalHeatLimit M θ t) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → wpOrbitalHeatLimit M θ t ≤ C*Real.sqrt t) ∧
      ∀ t : ℝ, 1 ≤ t → wpOrbitalHeatLimit M θ t ≤ C/Real.sqrt t := by
  let α := a₀+1
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨Cs,hCs,Ns,hNs,hSmall⟩ :=
    actual_wp_small_time_orbital_mean Top MI AC B W Slices M N α⁻¹ (inv_pos.mpr hα)
  obtain ⟨Cl,hCl,Nl,hNl,hLarge⟩ :=
    actual_wp_orbital_heat_sub_one_mean Top A AC B W hGraph E hE S RH MI Slices M N α hα
  let K := 2*Real.exp (1/4)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := Cs + (1+K)*Cl
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsC : Cs ≤ C := le_add_of_nonneg_right (mul_nonneg (by linarith) hCl.le)
  have hClC : Cl ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hK hCl.le]
  have hKClC : K*Cl ≤ C := by
    dsimp only [C]
    linarith
  refine ⟨C,hC,fun θ hθ => ?_⟩
  obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ hθ.1
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _=>0)
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let Y (i : ℕ) (t : ℝ) (X : Ω i) := (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)
  let m (t : ℝ) (i : ℕ) := ∫ X, Y i t X ∂μ i
  let b (t : ℝ) := wpOrbitalHeatLimit M θ t
  have hM (t : ℝ) (ht : 0 < t) : Tendsto (m t) atTop (𝓝 (b t)) :=
    actual_wp_real_orbital_heat_mean_tendsto W Top MI AC Slices M N gs ns hn θ hθ.1 hRate t ht
  have hInt (t : ℝ) (ht : 0 < t) : ∀ᶠ i in atTop, Integrable (Y i t) (μ i) :=
    (actual_wp_real_orbital_heat_limit_L1 W Top MI AC Slices M N gs ns hn θ hθ.1 hRate t ht).1
  have hWide : ∀ᶠ i in atTop, (gs i:ℝ)/(ns i:ℝ) ≤ α :=
    hRate.eventually_le_const (lt_of_le_of_lt hθ.2 (by dsimp [α]; linarith))
  have hNonneg (t : ℝ) (ht : 0 < t) : 0 ≤ b t := by
    apply ge_of_tendsto (hM t ht)
    exact Eventually.of_forall (fun i => integral_nonneg (fun X =>
      div_nonneg (actual_wp_full_heat_orbital_real_nonnegative W X t ht).2 (Nat.cast_nonneg _)))
  have hShort (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : b t ≤ Cs*Real.sqrt t := by
    apply le_of_tendsto (hM t ht)
    filter_upwards [hWide,hn.eventually_ge_atTop Ns] with i hi hn'
    have hnR : 0 < (ns i:ℝ) := by exact_mod_cast (show 0 < ns i by omega)
    have hD : (gs i:ℝ) ≤ α*(ns i:ℝ) := (div_le_iff₀ hnR).mp hi
    have hD' : α⁻¹*(gs i:ℝ) ≤ (ns i:ℝ) := by
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ hα).mpr (by simpa only [mul_comm] using hD)
    exact (hSmall (gs i) (ns i) hn' hD' t ht ht₁).2
  have hLong (t : ℝ) (ht₂ : 2 ≤ t) : b t ≤ Cl/Real.sqrt t := by
    have ht : 0 < t := by linarith
    have hN : Tendsto (fun i => 1/(ns i:ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (1:ℝ)
    have hT : Tendsto (fun i => m t i - 1/(ns i:ℝ)) atTop (𝓝 (b t)) := by
      simpa only [sub_zero] using (hM t ht).sub hN
    apply le_of_tendsto hT
    filter_upwards [hWide,hn.eventually_ge_atTop Nl,hInt t ht] with i hi hn' hI
    have hnR : 0 < (ns i:ℝ) := by exact_mod_cast (show 0 < ns i by omega)
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    let : IsProbabilityMeasure (μ i) := positive_cusps_probability G (gs i) (ns i) hs (by omega)
    have hD := (div_le_iff₀ hnR).mp hi
    obtain ⟨hIt,hE⟩ := hLarge (gs i) (ns i) hn' hD t ht₂
    have hm : m t i - 1/(ns i:ℝ) = ∫ X : Ω i, Y i t X - 1/(ns i:ℝ) ∂μ i := by
      rw [integral_sub hI (integrable_const _),integral_const]
      simp [m]
      rfl
    rw [hm]
    refine (integral_mono (hI.sub (integrable_const _)) hIt (fun X => ?_)).trans hE
    change (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ) - 1/(ns i:ℝ) ≤ _
    rw [←sub_div, ← Complex.one_re, ← Complex.sub_re]
    exact div_le_div_of_nonneg_right (Complex.re_le_norm _) hnR.le
  have hMiddle (t : ℝ) (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) : b t ≤ K * b 2 := by
    have ht : 0 < t := zero_lt_one.trans_le ht₁
    have hT : Tendsto (fun i => m t i - K*m 2 i) atTop (𝓝 (b t - K*b 2)) :=
      (hM t ht).sub ((hM 2 (by norm_num)).const_mul K)
    apply sub_nonpos.mp
    apply le_of_tendsto hT
    filter_upwards [hn.eventually_ge_atTop 3,hInt t ht,hInt 2 (by norm_num)] with i hn' hIt hIt₂
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    apply sub_nonpos.mpr
    rw [show K*m 2 i = ∫ X, K*Y i 2 X ∂μ i from (integral_const_mul _ _).symm]
    apply integral_mono hIt (hIt₂.const_mul K)
    intro X
    change (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ) ≤
      K*((actualWpFullHeatOrbital W X (2:ℂ)).re/(ns i:ℝ))
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (actual_wp_orbital_heat_between_one_two W hs X t ht₁ ht₂)
      (Nat.cast_nonneg _)
  refine ⟨hNonneg,fun t ht ht₁ => (hShort t ht ht₁).trans
    (mul_le_mul_of_nonneg_right hCsC (Real.sqrt_nonneg _)),?_⟩
  intro t ht
  by_cases h : 2 ≤ t
  · exact (hLong t h).trans (div_le_div_of_nonneg_right hClC (Real.sqrt_nonneg _))
  · have ht₂ : t ≤ 2 := le_of_not_ge h
    have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr (zero_lt_one.trans_le ht)
    calc
      _ ≤ K*b 2 := hMiddle t ht ht₂
      _ ≤ (K*Cl)/Real.sqrt 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hLong 2 le_rfl) hK
      _ ≤ (K*Cl)/Real.sqrt t :=
        div_le_div_of_nonneg_left (mul_nonneg hK hCl.le) hsqrt (Real.sqrt_le_sqrt ht₂)
      _ ≤ C/Real.sqrt t := div_le_div_of_nonneg_right hKClC hsqrt.le

end WP.V5.Stage1.RegularizedHeat
