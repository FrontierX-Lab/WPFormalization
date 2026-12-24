import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail

/-! Compact spectral cutoffs approximate the actual real heat with the
literal expected (V.13) error of the intrinsic Jordan total variation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.ActualEisensteinResidualSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

private theorem source_actual_intrinsic_pairings {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0<t) :
    let J := sourceIntrinsicJordanPair W hGraph E hE hs X
    (actualWpRegularizedHeat W hGraph E hE X (t:ℂ) =
      Complex.ofReal ((∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂J.1.toMeasure)-
        (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂J.2.toMeasure))) ∧
    ∀ F : C_c(ℝ≥0,ℝ), actualWpCompactSigned W hGraph E hE X F =
      (∫ x, F x ∂J.1.toMeasure)-(∫ x, F x ∂J.2.toMeasure) := by
  dsimp only
  let l := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  let e := E g n hs X
  let hg := hGraph g n hs X
  let he := hE g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
  let p := actualNNRealPair l.group C e hg he hf
  have hReal (s : ℝ) (hs : 0<s) :
      Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) p.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) p.2.toMeasure := by
    have hh := actualNNReal_heat_integrable l.group C e hg he hf (s:ℂ)
      (by simpa only [Complex.ofReal_re] using hs)
    exact ⟨by simpa only [real_heat_norm] using hh.1.norm,by simpa only [real_heat_norm] using hh.2.norm⟩
  have hp := (hReal 1 one_pos).1
  have hn := (hReal 1 one_pos).2
  let j := localJordanPair p hp hn
  have hSame : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p :=
    localJordanPair_represents p hp hn
  have hLe := localJordanPair_le p hp hn
  have hInt := actualNNReal_heat_integrable l.group C e hg he hf (t:ℂ)
    (by simpa only [Complex.ofReal_re] using ht)
  have hEq := radonPair_complex_integral_same p j hSame.symm (fun x : ℝ≥0 => heatTest (t:ℂ) x)
    hInt.1 hInt.2 (hInt.1.mono_measure hLe.1) (hInt.2.mono_measure hLe.2)
  constructor
  · rw [actualWpRegularizedHeat,dite_eq_left hs]
    change ((∫ x : ℝ≥0, heatTest (t:ℂ) x ∂p.1.toMeasure) -
      (∫ x : ℝ≥0, heatTest (t:ℂ) x ∂p.2.toMeasure)) =
      Complex.ofReal ((∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂j.1.toMeasure) -
        (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂j.2.toMeasure))
    rw [hEq]
    simp only [heatTest_ofReal,integral_complex_ofReal,Complex.ofReal_sub]
  · intro F
    rw [actualWpCompactSigned,dite_eq_left hs]
    change WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p) F =
      WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
        (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j) F
    rw [hSame]

/-- The real-time source compact heat differs from its original uncut
signed heat by at most the actual weighted absolute variation tail. -/
theorem actual_wp_real_heat_cutoff_error {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0<t) (B : ℝ≥0) :
    ‖actualWpRegularizedHeat W hGraph E hE X (t:ℂ)/(n:ℂ) -
      (actualWpCompactSigned W hGraph E hE X (prefixTaper t B 0)/(n:ℝ):ℝ)‖ ≤
      actualWpVariationHeatTail W hGraph E hE X t B := by
  let J := sourceIntrinsicJordanPair W hGraph E hE hs X
  let μ := actualWpIntrinsicVariation W hGraph E hE X
  have hμ : μ = J.1.toMeasure+J.2.toMeasure :=
    actualWpIntrinsicVariation_eq_sourceIntrinsicJordanPair W hGraph E hE hs X
  let w (x : ℝ≥0) := Real.exp (-t*(x:ℝ))
  let V := prefixTaper t B 0
  obtain ⟨hHeat,hPair⟩ := source_actual_intrinsic_pairings W hGraph E hE hs X t ht
  have hI : Integrable w μ := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht).1
  rw [hμ] at hI
  have hP : Integrable (fun x => V x) J.1.toMeasure := V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport
  have hN : Integrable (fun x => V x) J.2.toMeasure := V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport
  have h0 (x : ℝ≥0) : 0 ≤ w x-V x := by
    rw [show V x = _ from prefixTaper_value t B 0 x]
    apply sub_nonneg.mpr
    exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
  have hF (x : ℝ≥0) : w x-V x ≤ (Ici B).indicator w x := by
    by_cases hx : x ∈ Ici B
    · rw [Set.indicator_of_mem hx]
      apply sub_le_self
      rw [show V x = _ from prefixTaper_value t B 0 x]
      apply mul_nonneg (Real.exp_pos _).le
      exact le_min zero_le_one (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]
      have hreal : (x:ℝ) ≤ (B:ℝ) := (lt_of_not_ge (show ¬ B ≤ x from hx)).le
      have hge : (1:ℝ) ≤ 1+((0:ℝ)+1)*((B:ℝ)-(x:ℝ)) := by simp; linarith
      rw [show V x = _ from prefixTaper_value t B 0 x,Nat.cast_zero,min_eq_left (hge.trans (le_max_right _ _)),mul_one,sub_self]
  let a : ℝ := ∫ x, w x - V x ∂J.1.toMeasure
  let b : ℝ := ∫ x, w x - V x ∂J.2.toMeasure
  have hAb : |a-b| ≤ ∫ x in Ici B, w x ∂μ := by
    have hae (j : Measure ℝ≥0) (hIj : Integrable w j) (hVj : Integrable (fun x=>V x) j) :
        (∫ x, w x-V x ∂j) ≤ ∫ x in Ici B, w x ∂j := by
      rw [←integral_indicator measurableSet_Ici]
      exact integral_mono (hIj.sub hVj) (hIj.indicator measurableSet_Ici) hF
    have hp := hae J.1.toMeasure hI.left_of_add_measure hP
    have hn := hae J.2.toMeasure hI.right_of_add_measure hN
    rw [hμ,Measure.restrict_add,integral_add_measure hI.left_of_add_measure.integrableOn hI.right_of_add_measure.integrableOn]
    have ha : 0 ≤ a := integral_nonneg h0
    have hb : 0 ≤ b := integral_nonneg h0
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha,abs_of_nonneg hb]; exact add_le_add hp hn)
  rw [hHeat,hPair V,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub]
  rw [Complex.norm_real,Real.norm_eq_abs,←sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
  have he : (∫ x, w x ∂J.1.toMeasure) - (∫ x, w x ∂J.2.toMeasure) -
      ((∫ x, V x ∂J.1.toMeasure) - (∫ x, V x ∂J.2.toMeasure)) = a-b := by
    unfold a b
    rw [integral_sub hI.left_of_add_measure hP,integral_sub hI.right_of_add_measure hN]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right hAb (Nat.cast_nonneg n)

include hGraph E hE in
/-- The original intrinsic (V.13) error passes to the deterministic limits
of all the real-time compact energy cutoffs. The bound is uniform in B. -/
theorem wp_real_heat_limit_cutoff_bound
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0<t) :
    ∃ C : ℝ, 0<C ∧ ∀ B : ℝ≥0,
      ‖wpRegularizedHeatLimit M θ (t:ℂ)-(wpCompactSignedLimit M θ (prefixTaper t B 0):ℂ)‖ ≤
        C*Real.exp (-t*(B:ℝ)/2) := by
  obtain ⟨C,hC,hEnv⟩ := actual_wp_expected_intrinsic_variation_tail W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  refine ⟨C,hC,fun B => ?_⟩
  obtain ⟨hIY,hLY⟩ := actual_wp_regularized_heat_limit_L1 W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate (t:ℂ) (by simpa only [Complex.ofReal_re] using ht)
  obtain ⟨hIZ,hLZ⟩ := actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate
    (prefixTaper t B 0)
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let Y (i : ℕ) (X : Ω i) := actualWpRegularizedHeat W hGraph E hE X (t:ℂ)/(ns i:ℂ)
  let Z (i : ℕ) (X : Ω i) : ℂ := (actualWpCompactSigned W hGraph E hE X (prefixTaper t B 0)/(ns i:ℝ):ℝ)
  let y := wpRegularizedHeatLimit M θ (t:ℂ)
  let z : ℂ := (wpCompactSignedLimit M θ (prefixTaper t B 0):ℝ)
  let D := C*Real.exp (-t*(B:ℝ)/2)
  have hY : Tendsto (fun i => ∫ X, ‖Y i X-y‖ ∂p i) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hLY
  have hZ : Tendsto (fun i => ∫ X, ‖Z i X-z‖ ∂p i) atTop (𝓝 0) := by
    simpa only [Z,z,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hLZ
  have hLim := (hY.add hZ).add_const D
  rw [zero_add,zero_add] at hLim
  apply ge_of_tendsto hLim
  filter_upwards [hn.eventually_ge_atTop 3,hIY,hIZ,hEnv] with i hni hiY hiZ hEV
  let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G _ _
    (by unfold WP.Stable; omega) (by omega)
  have hYI : Integrable (fun X => ‖Y i X-y‖) (p i) := (hiY.sub (integrable_const _)).norm
  have hZI : Integrable (fun X => ‖Z i X-z‖) (p i) := (hiZ.ofReal.sub (integrable_const _)).norm
  let V (X : Ω i) := actualWpVariationHeatTail W hGraph E hE X t B
  have hVI : Integrable V (p i) := (hEV B).1
  have hYZ : Integrable (fun X => ‖Y i X-y‖+‖Z i X-z‖) (p i) := hYI.add hZI
  have hBound := integral_mono (integrable_const ‖y-z‖) (hYZ.add hVI) (fun X => by
    change ‖y-z‖ ≤ ‖Y i X-y‖+‖Z i X-z‖+V X
    have h₁ := dist_triangle y (Y i X) z
    have h₂ := dist_triangle (Y i X) (Z i X) z
    simp only [dist_eq_norm] at h₁ h₂
    rw [norm_sub_rev y (Y i X)] at h₁
    have hp := actual_wp_real_heat_cutoff_error W hGraph E hE
      (show WP.Stable (gs i) (ns i) from by unfold WP.Stable; omega) X t ht B
    change ‖Y i X-Z i X‖ ≤ V X at hp
    linarith)
  dsimp only [Pi.add_apply] at hBound
  rw [integral_add hYZ hVI,integral_add hYI hZI] at hBound
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hBound
  exact hBound.trans (add_le_add le_rfl (hEV B).2)

end WP.V5.Stage1.RegularizedHeat
