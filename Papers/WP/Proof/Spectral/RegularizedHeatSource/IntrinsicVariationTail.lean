import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralEnvelope
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.IntrinsicJordanHeat
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-! The absolute variation tail in (V.13) is taken against the canonical
intrinsic Jordan measure on the actual WP source. -/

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
open WP.V5.Stage1.RegularizedHeat.WeightedJordan WP.Geometry.HyperbolicModel
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph)

private def variationOfEnergyMeasures (positive negative : Measure ℝ≥0) : Measure ℝ≥0 :=
  let weightedPositive := weightedMeasure positive 1
  let weightedNegative := weightedMeasure negative 1
  weightedMeasure (weightedPositive - weightedNegative) (-1) +
    weightedMeasure (weightedNegative - weightedPositive) (-1)

/-- The intrinsic variation of the actual signed spectral measure. The two
finite time-one Jordan components are unweighted by the inverse heat density. -/
def actualWpIntrinsicVariation (_hE : SourceEisensteinIdentification W hGraph E)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : Measure ℝ≥0 :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    variationOfEnergyMeasures (actualPositiveEnergyMeasure l.group C e (hGraph g n hs X))
      (actualNegativeEnergyMeasure l.group C e)
  else 0

private theorem localJordanPair_measure_sum (μ : WP.Probability.RadonDifferencePair ℝ≥0)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) μ.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) μ.2.toMeasure) :
    (localJordanPair μ hp hn).1.toMeasure + (localJordanPair μ hp hn).2.toMeasure =
      variationOfEnergyMeasures μ.1.toMeasure μ.2.toMeasure := by
  let positive := weightedMeasure μ.1.toMeasure 1
  let negative := weightedMeasure μ.2.toMeasure 1
  let _ : IsFiniteMeasure positive := weightedMeasure_finite μ.1.toMeasure 1 hp
  let _ : IsFiniteMeasure negative := weightedMeasure_finite μ.2.toMeasure 1 hn
  let signed := positive.toSignedMeasure - negative.toSignedMeasure
  change weightedMeasure signed.toJordanDecomposition.posPart (-1) +
    weightedMeasure signed.toJordanDecomposition.negPart (-1) = _
  rw [show signed.toJordanDecomposition = Measure.jordanDecompositionOfToSignedMeasureSub
    positive negative from Measure.toJordanDecomposition_toSignedMeasure_sub]
  rfl

variable (hE : SourceEisensteinIdentification W hGraph E)

/-- The actual intrinsic Jordan pair with the same representative used by
`actualWpIntrinsicVariation`. -/
def sourceIntrinsicJordanPair {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : WP.Probability.RadonDifferencePair ℝ≥0 :=
  let l := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  let e := E g n hs X
  let hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
  let μ := actualNNRealPair l.group C e (hGraph g n hs X) (hE g n hs X) hf
  let hI := actualNNReal_heat_integrable l.group C e (hGraph g n hs X) (hE g n hs X) hf (1:ℂ) (by norm_num)
  have hone : (1:ℂ) = ((1:ℝ):ℂ) := Complex.ofReal_one.symm
  localJordanPair μ (by simpa only [hone,real_heat_norm] using hI.1.norm)
    (by simpa only [hone,real_heat_norm] using hI.2.norm)

theorem actualWpIntrinsicVariation_eq_sourceIntrinsicJordanPair {g n : ℕ}
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    let J := sourceIntrinsicJordanPair W hGraph E hE hs X
    actualWpIntrinsicVariation W hGraph E hE X = J.1.toMeasure + J.2.toMeasure := by
  let l := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  let e := E g n hs X
  let hg := hGraph g n hs X
  let he := hE g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
  let μ := actualNNRealPair l.group C e hg he hf
  have hi := actualNNReal_heat_integrable l.group C e hg he hf (1:ℂ) (by norm_num)
  have hone : (1:ℂ) = ((1:ℝ):ℂ) := Complex.ofReal_one.symm
  have hp : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) μ.1.toMeasure := by
    simpa only [hone, real_heat_norm] using hi.1.norm
  have hn : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) μ.2.toMeasure := by
    simpa only [hone, real_heat_norm] using hi.2.norm
  have hMeasures := actualNNRealPair_energy_measures l.group C e hg he hf
  rw [actualWpIntrinsicVariation, dite_eq_left hs]
  change variationOfEnergyMeasures (actualPositiveEnergyMeasure l.group C e hg)
    (actualNegativeEnergyMeasure l.group C e) =
      (localJordanPair μ hp hn).1.toMeasure + (localJordanPair μ hp hn).2.toMeasure
  rw [← hMeasures.1, ← hMeasures.2]
  exact (localJordanPair_measure_sum μ hp hn).symm

/-- Finite exponential weighting of the canonical signed measure at the
actual source. Its total variation is the weighted intrinsic variation. -/
def actualWpWeightedSigned {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) : SignedMeasure ℝ≥0 :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e (hGraph g n hs X) (hE g n hs X) hf
    have hi := actualNNReal_heat_integrable l.group C e (hGraph g n hs X) (hE g n hs X) hf (t:ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    weightedSigned μ t (by simpa only [real_heat_norm] using hi.1.norm)
      (by simpa only [real_heat_norm] using hi.2.norm)
  else 0

theorem actual_wp_weighted_signed_totalVariation {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) :
    (actualWpWeightedSigned W hGraph E hE X t ht).totalVariation =
      weightedMeasure (actualWpIntrinsicVariation W hGraph E hE X) t := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hI (s : ℝ) (hs : 0 < s) :
        Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) μ.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) μ.2.toMeasure := by
      have hh := actualNNReal_heat_integrable l.group C e hg he hf (s:ℂ)
        (by simpa only [Complex.ofReal_re] using hs)
      exact ⟨by simpa only [real_heat_norm] using hh.1.norm, by simpa only [real_heat_norm] using hh.2.norm⟩
    have hp := (hI 1 one_pos).1
    have hn := (hI 1 one_pos).2
    have htp := (hI t ht).1
    have htn := (hI t ht).2
    rw [actualWpWeightedSigned, dite_eq_left hs,
      actualWpIntrinsicVariation_eq_sourceIntrinsicJordanPair W hGraph E hE hs X]
    change (weightedSigned μ t htp htn).totalVariation =
      weightedMeasure ((localJordanPair μ hp hn).1.toMeasure + (localJordanPair μ hp hn).2.toMeasure) t
    have hh := localJordanPair_weighted_parts μ hp hn t htp htn
    rw [SignedMeasure.totalVariation,hh.1,hh.2]
    unfold weightedMeasure
    rw [withDensity_add_measure]
  · simp only [actualWpWeightedSigned,actualWpIntrinsicVariation,dite_eq_right hs,SignedMeasure.totalVariation_zero,
      weightedMeasure,withDensity_zero_left]

/-- The original intrinsic Jordan variation has the actual (V.12)
pointwise heat bound, with the surface area controlled by Gauss--Bonnet. -/
theorem actual_wp_intrinsic_variation_heat_bound {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) (actualWpIntrinsicVariation W hGraph E hE X) ∧
    (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂actualWpIntrinsicVariation W hGraph E hE X) ≤
      (actualWpRegularizedHeat W hGraph E hE X (t:ℂ)).re+
        heatVariationConstant t*(2*Real.pi*(2*(g:ℝ)+(n:ℝ))) := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hI (s : ℝ) (hs : 0 < s) :
        Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) μ.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => Real.exp (-s*(x:ℝ))) μ.2.toMeasure := by
      have hh := actualNNReal_heat_integrable l.group C e hg he hf (s:ℂ)
        (by simpa only [Complex.ofReal_re] using hs)
      exact ⟨by simpa only [real_heat_norm] using hh.1.norm, by simpa only [real_heat_norm] using hh.2.norm⟩
    have hp := (hI 1 one_pos).1
    have hn := (hI 1 one_pos).2
    have htp := (hI t ht).1
    have htn := (hI t ht).2
    have hq := localJordanPair_heat_integrable μ hp hn t htp htn
    have hRe : (actualWpRegularizedHeat W hGraph E hE X (t:ℂ)).re =
        (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂μ.1.toMeasure) -
          (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂μ.2.toMeasure) := by
      rw [actualWpRegularizedHeat,dite_eq_left hs]
      change ((∫ x : ℝ≥0, heatTest (t:ℂ) x ∂μ.1.toMeasure)-
        (∫ x : ℝ≥0, heatTest (t:ℂ) x ∂μ.2.toMeasure)).re = _
      simp only [heatTest_ofReal,integral_complex_ofReal,Complex.sub_re,Complex.ofReal_re]
    have hNeg := actual_negative_pair_heat_area l.group C e hg he hf t ht
    have hArea : OrbitSurface.area l.group univ = (A.model g n X).surface.area univ := by
      have hm := (sourceIsometry_area (A.model g n X).surface (hc g n X) l).measure_preimage
        (s:=univ) MeasurableSet.univ
      simpa only [preimage_univ] using hm
    have hAreaBound : (OrbitSurface.area l.group univ).toReal ≤ 2*Real.pi*(2*(g:ℝ)+(n:ℝ)) := by
      rw [hArea,←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
      have hgn : (2 : ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (show 0 ≤ 2*(g:ℝ)-2+(n:ℝ) by linarith))]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [actualWpIntrinsicVariation_eq_sourceIntrinsicJordanPair W hGraph E hE hs X]
    change Integrable _ ((localJordanPair μ hp hn).1.toMeasure+(localJordanPair μ hp hn).2.toMeasure) ∧ _
    refine ⟨hq.1.add_measure hq.2,?_⟩
    change (∫ x : ℝ≥0, Real.exp (-t*(x:ℝ)) ∂((localJordanPair μ hp hn).1.toMeasure+
      (localJordanPair μ hp hn).2.toMeasure)) ≤ _
    rw [localJordanPair_variation_heat μ hp hn t htp htn,hRe]
    have hV := weightedSigned_totalVariation_real_le μ t htp htn
    have hC := mul_le_mul_of_nonneg_left hAreaBound (heatVariationConstant_pos t).le
    change (∫ x : ℝ≥0, Real.exp (-t * (x:ℝ)) ∂μ.2.toMeasure) ≤ _ at hNeg
    linarith
  · rw [actualWpIntrinsicVariation,dite_eq_right hs,actualWpRegularizedHeat,dite_eq_right hs,
      integral_zero_measure,Complex.zero_re,zero_add]
    exact ⟨integrable_zero_measure,by positivity [heatVariationConstant_pos t]⟩

/-- Actual nonnegative normalization of the tail integral in (V.13). -/
def actualWpVariationHeatTail {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (B : ℝ≥0) : ℝ :=
  (∫ x in Ici B, Real.exp (-t*(x:ℝ)) ∂actualWpIntrinsicVariation W hGraph E hE X)/(n:ℝ)

/-- The first inequality of (V.13) on each actual surface, with the exact
closed energy tail and the half-time intrinsic variation on its right. -/
theorem actual_wp_intrinsic_variation_tail_pointwise {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) (B : ℝ≥0) :
    0 ≤ actualWpVariationHeatTail W hGraph E hE X t B ∧
    actualWpVariationHeatTail W hGraph E hE X t B ≤ Real.exp (-t*(B:ℝ)/2)*
      ((∫ x : ℝ≥0, Real.exp (-(t/2)*(x:ℝ)) ∂actualWpIntrinsicVariation W hGraph E hE X)/(n:ℝ)) := by
  let μ := actualWpIntrinsicVariation W hGraph E hE X
  have ht' : 0 < t/2 := half_pos ht
  have hIt := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht).1
  have hIth := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X (t/2) ht').1
  have hpow (x : ℝ≥0) (hx : x ∈ Ici B) : Real.exp (-t*(x:ℝ)) ≤
      Real.exp (-t*(B:ℝ)/2)*Real.exp (-(t/2)*(x:ℝ)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : (B:ℝ) ≤ (x:ℝ) := hx
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]
  have hSet := integral_mono_ae hIt.integrableOn ((hIth.const_mul (Real.exp (-t*(B:ℝ)/2))).integrableOn)
    ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all μ hpow))
  have hWhole : (∫ x in Ici B, Real.exp (-(t/2)*(x:ℝ)) ∂μ) ≤
      ∫ x, Real.exp (-(t/2)*(x:ℝ)) ∂μ :=
    setIntegral_le_integral hIth (ae_of_all μ (fun _ => (Real.exp_pos _).le))
  change 0 ≤ (∫ x in Ici B, Real.exp (-t*(x:ℝ)) ∂μ)/(n:ℝ) ∧ _
  refine ⟨div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) (Nat.cast_nonneg n),?_⟩
  rw [integral_const_mul] at hSet
  have hr := hSet.trans (mul_le_mul_of_nonneg_left hWhole (Real.exp_pos (-t*(B:ℝ)/2)).le)
  unfold actualWpVariationHeatTail
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (Nat.cast_nonneg n)

/-- A single nonnegative integrable WP envelope bounds the actual (V.13)
tails at all energy thresholds, after the explicit exponential factor. -/
theorem actual_wp_intrinsic_variation_tail_envelope
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ∃ f : G.Moduli (gs i) (ns i) (fun _ => 0) → ℝ,
        Integrable f (wpProbability G (gs i) (ns i)) ∧ (∀ X, 0 ≤ f X) ∧
        (∫ X, f X ∂wpProbability G (gs i) (ns i)) ≤ C ∧
        ∀ X B, actualWpVariationHeatTail W hGraph E hE X t B ≤ Real.exp (-t*(B:ℝ)/2)*f X := by
  let s : ℝ := t/2
  have hs : 0 < s := half_pos ht
  obtain ⟨C,hC,hEnv⟩ := actual_wp_regularized_heat_expected_envelope W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate s hs
  let K := heatVariationConstant s*(2*Real.pi*(2*(θ+1)+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity [heatVariationConstant_pos s]
  refine ⟨C+K,by positivity,?_⟩
  have hR := hRate.eventually_le_const (show θ < θ+1 by linarith)
  filter_upwards [hEnv,hn.eventually_ge_atTop 3,hR] with i hi hni hRatei
  obtain ⟨f,hf,hfC,hfb⟩ := hi
  let _ := positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) (by omega)
  have hf0 (X : G.Moduli (gs i) (ns i) (fun _ => 0)) : 0 ≤ f X :=
    (norm_nonneg _).trans (hfb X (s:ℂ) (by simp))
  refine ⟨fun X => f X+K,hf.add (integrable_const K),fun X => add_nonneg (hf0 X) hK,?_,?_⟩
  · rw [integral_add hf (integrable_const K)]
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
      add_le_add hfC (show K ≤ K from le_rfl)
  · intro X B
    refine (actual_wp_intrinsic_variation_tail_pointwise W hGraph E hE X t ht B).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hnR : 0 < (ns i:ℝ) := by exact_mod_cast (by omega : 0 < ns i)
    have hArea := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X s hs).2
    have hTerm := (Complex.re_le_norm (actualWpRegularizedHeat W hGraph E hE X (s:ℂ)/(ns i:ℂ))).trans
      (hfb X (s:ℂ) (by simp))
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_re] at hTerm
    have hTop : 2*(gs i:ℝ)+(ns i:ℝ) ≤ (2*(θ+1)+1)*(ns i:ℝ) := by
      linarith [(div_le_iff₀ hnR).mp hRatei]
    have hTop' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTop (show 0 ≤ 2*Real.pi by positivity))
      (heatVariationConstant_pos s).le
    calc
      _ ≤ ((actualWpRegularizedHeat W hGraph E hE X (s:ℂ)).re+
          heatVariationConstant s*(2*Real.pi*(2*(gs i:ℝ)+(ns i:ℝ))))/(ns i:ℝ) :=
        div_le_div_of_nonneg_right hArea hnR.le
      _ ≤ f X+K := by
        apply (div_le_iff₀ hnR).mpr
        calc
          _ ≤ f X*(ns i:ℝ) + heatVariationConstant s*(2*Real.pi*((2*(θ+1)+1)*(ns i:ℝ))) :=
            add_le_add ((div_le_iff₀ hnR).mp hTerm) hTop'
          _ = _ := by unfold K; ring

end WP.V5.Stage1.RegularizedHeat
