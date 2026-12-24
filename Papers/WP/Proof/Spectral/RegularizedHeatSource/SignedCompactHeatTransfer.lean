import Papers.WP.Proof.Spectral.RegularizedHeatSource.WeightedHeatApproximation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralEnvelope

/-! The weighted polynomial approximation acts on the same two signed
spectral representatives as both the compact pairing and heat law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Spectral
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualVariation WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.Geometry.HyperbolicModel
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal Polynomial BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- Original compact pairing (19.9) on the canonical signed Radon object. -/
def actualWpCompactSigned (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) : ℝ :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let μ := actualPositiveEnergyMeasure l.group C (E g n hs X) (hGraph g n hs X)
    let ν := actualNegativeEnergyMeasure l.group C (E g n hs X)
    (∫ x : ℝ≥0, F x ∂μ) - (∫ x : ℝ≥0, F x ∂ν)
  else 0

/-- Finite positive-time heat combination in the original spectral sum. -/
def actualWpHeatPolynomial (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * (actualWpRegularizedHeat W hGraph E hE X ((t+(k:ℝ)):ℂ)).re

private lemma heat_polynomial_expand (t : ℝ) (p : ℝ[X]) (x : ℝ≥0) :
    Real.exp (-t*(x:ℝ))*p.eval (Real.exp (-(x:ℝ))) =
      ∑ k ∈ p.support, p.coeff k*Real.exp (-(t+(k:ℝ))*(x:ℝ)) := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [←Real.exp_nat_mul,show -(t+(k:ℝ))*(x:ℝ) = -t*(x:ℝ)+(k:ℝ)*(-(x:ℝ)) by ring,Real.exp_add]
  ring

/-- Error of the actual compact pairing approximant is at most its
weighted uniform test error times the V.12 source bound. -/
theorem actual_wp_compact_heat_polynomial_error (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 ≤ ε) (p : ℝ[X])
    (happ : ∀ x : ℝ≥0,
      |F x-Real.exp (-t*(x:ℝ))*p.eval (Real.exp (-(x:ℝ)))| ≤ ε*Real.exp (-t*(x:ℝ))) :
    |actualWpCompactSigned W hGraph E hE X F-actualWpHeatPolynomial W hGraph E hE X t p| ≤
      ε*((actualWpRegularizedHeat W hGraph E hE X (t:ℂ)).re+
        heatVariationConstant t*(2*Real.pi*(2*(g:ℝ)+(n:ℝ)))) := by
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    let Gt (t : ℝ) (x : ℝ≥0) := Real.exp (-t*(x:ℝ))
    let V (x : ℝ≥0) := Gt t x*p.eval (Real.exp (-(x:ℝ)))
    have hInt (t : ℝ) (ht : 0 < t) : Integrable (Gt t) μ.1.toMeasure ∧ Integrable (Gt t) μ.2.toMeasure := by
      have hh := actualNNReal_heat_integrable l.group C e hg he hf (t : ℂ)
        (by simpa only [Complex.ofReal_re] using ht)
      exact ⟨by simpa only [Gt,real_heat_norm] using hh.1.norm,
        by simpa only [Gt,real_heat_norm] using hh.2.norm⟩
    have hV : V = (fun x => ∑ k ∈ p.support, p.coeff k * Gt (t+(k:ℝ)) x) :=
      funext (heat_polynomial_expand t p)
    have htr (k : ℕ) : 0 < t+(k:ℝ) := by positivity
    have hVp : Integrable V μ.1.toMeasure := by
      rw [hV]
      exact integrable_finsetSum _ (fun k _ => ((hInt _ (htr k)).1).const_mul _)
    have hVn : Integrable V μ.2.toMeasure := by
      rw [hV]
      exact integrable_finsetSum _ (fun k _ => ((hInt _ (htr k)).2).const_mul _)
    have hRe (s : ℝ) : (actualWpRegularizedHeat W hGraph E hE X (s:ℂ)).re =
        (∫ x, Gt s x ∂μ.1.toMeasure)-(∫ x, Gt s x ∂μ.2.toMeasure) := by
      rw [actualWpRegularizedHeat,dite_eq_left hs]
      change ((∫ x : ℝ≥0,heatTest (s:ℂ) x ∂μ.1.toMeasure)-
        (∫ x : ℝ≥0,heatTest (s:ℂ) x ∂μ.2.toMeasure)).re = _
      simp only [Gt,heatTest_ofReal,integral_complex_ofReal,Complex.sub_re,Complex.ofReal_re]
    have hp : actualWpHeatPolynomial W hGraph E hE X t p =
        (∫ x, V x ∂μ.1.toMeasure)-(∫ x, V x ∂μ.2.toMeasure) := by
      have hIR (m : Measure ℝ≥0) (hIm : ∀ k : ℕ, Integrable (Gt (t+(k:ℝ))) m) :
          (∫ x, V x ∂m) = ∑ k ∈ p.support, p.coeff k*(∫ x, Gt (t+(k:ℝ)) x ∂m) := by
        change integral m V = _
        rw [hV,integral_finsetSum _ (fun k _ => (hIm k).const_mul _)]
        exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
      unfold actualWpHeatPolynomial
      rw [hIR _ (fun k => (hInt _ (htr k)).1),hIR _ (fun k => (hInt _ (htr k)).2),←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [←Complex.ofReal_add,hRe,mul_sub]
    have hf₁ : Integrable (fun x => F x) μ.1.toMeasure := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
    have hf₂ : Integrable (fun x => F x) μ.2.toMeasure := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
    have hplus := norm_integral_le_of_norm_le (f:=fun x => F x-V x) ((hInt t ht).1.const_mul ε)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using happ x))
    have hneg := norm_integral_le_of_norm_le (f:=fun x => F x-V x) ((hInt t ht).2.const_mul ε)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using happ x))
    rw [integral_sub hf₁ hVp,integral_const_mul,Real.norm_eq_abs] at hplus
    rw [integral_sub hf₂ hVn,integral_const_mul,Real.norm_eq_abs] at hneg
    have hN := actual_negative_pair_heat_area l.group C e hg he hf t ht
    have hArea : OrbitSurface.area l.group univ = (A.model g n X).surface.area univ := by
      have hm := (sourceIsometry_area (A.model g n X).surface (hc g n X) l).measure_preimage
        (s := univ) MeasurableSet.univ
      simpa only [preimage_univ] using hm
    have hAreaBound : (OrbitSurface.area l.group univ).toReal ≤ 2*Real.pi*(2*(g:ℝ)+(n:ℝ)) := by
      rw [hArea,←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
      have hgn : (2 : ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (show 0 ≤ 2*(g:ℝ)-2+(n:ℝ) by linarith))]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hN' : (∫ x, Gt t x ∂μ.2.toMeasure) ≤
        heatVariationConstant t*(2*Real.pi*(2*(g:ℝ)+(n:ℝ)))/2 := by
      apply hN.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAreaBound (heatVariationConstant_pos t).le)
        (by norm_num)
    rw [actualWpCompactSigned,dite_eq_left hs,hp,hRe]
    change |((∫ x, F x ∂μ.1.toMeasure)-(∫ x, F x ∂μ.2.toMeasure))-
      ((∫ x, V x ∂μ.1.toMeasure)-(∫ x, V x ∂μ.2.toMeasure))| ≤ _
    rw [show ((∫ x, F x ∂μ.1.toMeasure)-(∫ x, F x ∂μ.2.toMeasure))-
      ((∫ x, V x ∂μ.1.toMeasure)-(∫ x, V x ∂μ.2.toMeasure)) =
      ((∫ x, F x ∂μ.1.toMeasure)-(∫ x, V x ∂μ.1.toMeasure))-
      ((∫ x, F x ∂μ.2.toMeasure)-(∫ x, V x ∂μ.2.toMeasure)) by ring]
    exact (abs_sub _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hN' hε])
  · simp only [actualWpCompactSigned,actualWpHeatPolynomial,actualWpRegularizedHeat,dite_eq_right hs,
      Complex.zero_re,mul_zero,Finset.sum_const_zero,sub_self,abs_zero,zero_add]
    positivity [heatVariationConstant_pos t]

end WP.V5.Stage1.RegularizedHeat
