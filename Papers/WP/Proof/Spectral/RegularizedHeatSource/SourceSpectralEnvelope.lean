import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralL1
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.WeightedDual

/-! An integrable WP envelope for the canonical spectral heat in each
closed positive half-plane. This uses the same positive pair and (V.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualVariation WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- The true full spectral heat on a closed positive half-plane is
controlled by its value at the real edge and the proved negative-pair mass. -/
theorem actual_wp_regularized_heat_halfplane_bound (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : 0 < t) (z : ℂ) (hz : t ≤ z.re) :
    ‖actualWpRegularizedHeat W hGraph E hE X z‖ ≤
      (actualWpRegularizedHeat W hGraph E hE X (t:ℂ)).re +
        heatVariationConstant t * (2*Real.pi*(2*(g:ℝ)+(n:ℝ))) := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hi := actualNNReal_heat_integrable l.group C e hg he hf (t : ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x:ℝ))) μ.1.toMeasure := by
      simpa only [real_heat_norm] using hi.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x:ℝ))) μ.2.toMeasure := by
      simpa only [real_heat_norm] using hi.2.norm
    have hB (x : ℝ≥0) : ‖heatTest z (x : ℝ)‖ ≤ Real.exp (-t * (x : ℝ)) := by
      rw [heatTest,Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hz) x.property
    have hpos := norm_integral_le_of_norm_le (f := fun x : ℝ≥0 => heatTest z (x : ℝ)) hp
      (ae_of_all _ hB)
    have hneg := norm_integral_le_of_norm_le (f := fun x : ℝ≥0 => heatTest z (x : ℝ)) hn
      (ae_of_all _ hB)
    have hnegArea := actual_negative_pair_heat_area l.group C e hg he hf t ht
    have hArea : OrbitSurface.area l.group univ = (A.model g n X).surface.area univ := by
      have hm := (sourceIsometry_area (A.model g n X).surface (hc g n X) l).measure_preimage
        (s := univ) MeasurableSet.univ
      simpa only [preimage_univ] using hm
    have hAreaBound : (OrbitSurface.area l.group univ).toReal ≤ 2*Real.pi*(2*(g:ℝ)+(n:ℝ)) := by
      rw [hArea,←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
      have hgn : (2 : ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (show 0 ≤ 2*(g:ℝ)-2+(n:ℝ) by linarith))]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [actualWpRegularizedHeat,dite_eq_left hs,actualWpRegularizedHeat,dite_eq_left hs]
    change ‖(∫ x : ℝ≥0,heatTest z x ∂μ.1.toMeasure) - (∫ x : ℝ≥0,heatTest z x ∂μ.2.toMeasure)‖ ≤
      ((∫ x : ℝ≥0,heatTest (t:ℂ) x ∂μ.1.toMeasure) - (∫ x : ℝ≥0,heatTest (t:ℂ) x ∂μ.2.toMeasure)).re + _
    simp_rw [heatTest_ofReal,integral_complex_ofReal,Complex.sub_re,Complex.ofReal_re]
    have hmul := mul_le_mul_of_nonneg_left hAreaBound (heatVariationConstant_pos t).le
    change (∫ x : ℝ≥0, Real.exp (-t * (x:ℝ)) ∂μ.2.toMeasure) ≤ _ at hnegArea
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [actualWpRegularizedHeat,dite_eq_right hs,actualWpRegularizedHeat,dite_eq_right hs,norm_zero,Complex.zero_re,zero_add]
    positivity [heatVariationConstant_pos t]

/-- One measurable integrable envelope controls the normalized canonical heat
simultaneously on the whole half-plane and has uniformly bounded WP mean. -/
theorem actual_wp_regularized_heat_expected_envelope
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ (∀ᶠ i in atTop,
      ∃ f : G.Moduli (gs i) (ns i) (fun _ => 0) → ℝ,
        Integrable f (wpProbability G (gs i) (ns i)) ∧
        (∫ X, f X ∂wpProbability G (gs i) (ns i)) ≤ B ∧
        ∀ X z, t ≤ z.re → ‖actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)‖ ≤ f X) := by
  obtain ⟨limit,-,hI,hL⟩ := actual_wp_regularized_spectral_heat_L1 W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate (t:ℂ) (by simpa only [Complex.ofReal_re] using ht)
  let U := ((2*Real.pi*(1+2*θ):ℝ):ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)+limit
  let B₀ := heatVariationConstant t * (2*Real.pi*(2*(θ+1)+1))
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity [heatVariationConstant_pos t]
  refine ⟨‖U‖+1+B₀,by positivity,?_⟩
  have hRt := hRate.eventually_le_const (show θ < θ+1 by linarith)
  filter_upwards [hn.eventually_ge_atTop 3,hRt,hI,hL.eventually_le_const (by norm_num : (0:ℝ)<1)]
    with i hni hRt hi hL
  let Ω := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p := wpProbability G (gs i) (ns i)
  let _ : IsProbabilityMeasure p := positive_cusps_probability G (gs i) (ns i)
    (by unfold WP.Stable; omega) (by omega)
  let Y (X : Ω) := actualWpRegularizedHeat W hGraph E hE X (t:ℂ) / (ns i : ℂ)
  have hIY : Integrable Y p := hi
  have hD : Integrable (fun X => ‖Y X-U‖) p := (hIY.sub (integrable_const U)).norm
  have hA : Integrable (fun X => ‖Y X‖) p := hIY.norm
  have hnR : 0 < (ns i : ℝ) := by exact_mod_cast (by omega : 0 < ns i)
  refine ⟨fun X => ‖Y X‖+B₀,hA.add (integrable_const B₀),?_,?_⟩
  · have hInt := integral_mono hA (hD.add (integrable_const ‖U‖)) (fun X => by
      change ‖Y X‖ ≤ ‖Y X-U‖+‖U‖
      exact (by simpa only [dist_eq_norm,sub_zero] using dist_triangle (Y X) U 0))
    dsimp only [Pi.add_apply] at hInt
    rw [integral_add hD (integrable_const ‖U‖)] at hInt
    rw [integral_add hA (integrable_const B₀)]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hInt ⊢
    have hL' : (∫ X, ‖Y X-U‖ ∂p) ≤ 1 := hL
    linarith
  · intro X z hz
    have h := actual_wp_regularized_heat_halfplane_bound W hGraph E hE X t ht z hz
    have hm := (div_le_iff₀ hnR).mp hRt
    have hA : 2*(gs i:ℝ)+(ns i:ℝ) ≤ (2*(θ+1)+1)*(ns i:ℝ) := by linarith
    have hG := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*Real.pi by positivity))
      (heatVariationConstant_pos t).le
    have hRe := Complex.re_le_norm (Y X)
    unfold Y at hRe
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_re] at hRe
    change ‖actualWpRegularizedHeat W hGraph E hE X z / (ns i:ℂ)‖ ≤ ‖Y X‖+B₀
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hnR).mpr
    have hRe' := (div_le_iff₀ hnR).mp hRe
    apply h.trans
    rw [Complex.ofReal_natCast] at hRe'
    change (actualWpRegularizedHeat W hGraph E hE X (t:ℂ)).re ≤ ‖Y X‖*(ns i:ℝ) at hRe'
    calc
      _ ≤ ‖Y X‖*(ns i:ℝ)+heatVariationConstant t*(2*Real.pi*((2*(θ+1)+1)*(ns i:ℝ))) :=
        add_le_add hRe' hG
      _ = _ := by unfold B₀; ring

end WP.V5.Stage1.RegularizedHeat
