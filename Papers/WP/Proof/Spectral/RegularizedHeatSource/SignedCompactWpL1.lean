import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedCompactHeatTransfer
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceCompactTimeL1
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

/-! The actual signed compact energy tests obey scalar WP L¹ convergence
by the heat-weighted approximation. Radon representation is a further step. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal Polynomial BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)

include T AC in
private theorem actual_wp_heat_polynomial_measurable {g n : ℕ} (t : ℝ) (ht : 0 < t) (p : ℝ[X]) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpHeatPolynomial W hGraph E hE X t p) := by
  unfold actualWpHeatPolynomial
  apply Finset.measurable_sum
  intro k hkm
  have htk : 0 < t+(k:ℝ) := by positivity
  have hpos : 0 < (((t+(k:ℝ)):ℝ):ℂ).re := by simpa only [Complex.ofReal_re] using htk
  simpa only [Complex.ofReal_add,Function.comp_def] using
    (Complex.continuous_re.measurable.comp
      (actual_wp_regularized_heat_measurable W hGraph E hE T AC _ hpos)).const_mul (p.coeff k)

include T AC in
/-- Borel regularity of the full signed energy test on WP moduli, obtained
using the actual heat-polynomial approximation and the actual variation bound. -/
theorem actual_wp_compact_signed_measurable {g n : ℕ} (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpCompactSigned W hGraph E hE X F) := by
  let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose p hp using fun j : ℕ => compact_energy_heat_weighted_polynomial F 1 (ε j) (hε j)
  refine measurable_of_tendsto_metrizable
    (f:=fun j X => actualWpHeatPolynomial W hGraph E hE X 1 (p j))
    (fun j => actual_wp_heat_polynomial_measurable W hGraph E hE T AC 1 one_pos (p j)) ?_
  apply tendsto_pi_nhds.mpr
  intro X
  let B := (actualWpRegularizedHeat W hGraph E hE X 1).re+
    heatVariationConstant 1*(2*Real.pi*(2*(g:ℝ)+(n:ℝ)))
  have hB (j : ℕ) : dist (actualWpHeatPolynomial W hGraph E hE X 1 (p j))
      (actualWpCompactSigned W hGraph E hE X F) ≤ ε j*B := by
    rw [Real.dist_eq,abs_sub_comm]
    exact actual_wp_compact_heat_polynomial_error W hGraph E hE X F 1 (ε j) one_pos (hε j).le (p j) (hp j)
  have hT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := hT.mul_const B
  rw [zero_mul] at hh
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [hh.eventually_lt_const hη] with j hj
  exact (hB j).trans_lt hj

variable (MI : MirzakhaniIntegration G H T)
  (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource S M)
  (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
  (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))

def wpHeatPolynomialLimit (M : HuangBorderedModuliFamily.{u,v,w} G) (θ t : ℝ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * (wpRegularizedHeatLimit M θ ((t+(k:ℝ)):ℂ)).re

include T AC MI N hn hθ hRate in
theorem actual_wp_heat_polynomial_L1 (t : ℝ) (ht : 0 < t) (f : ℝ[X]) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      actualWpHeatPolynomial W hGraph E hE X t f / (ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |actualWpHeatPolynomial W hGraph E hE X t f / (ns i:ℝ)-wpHeatPolynomialLimit M θ t f|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let Z (k : ℕ) : ℂ := ((t+(k:ℝ)):ℂ)
  let Y (i : ℕ) (k : ℕ) (X : Ω i) := actualWpRegularizedHeat W hGraph E hE X (Z k)/(ns i:ℂ)
  let L (k : ℕ) := wpRegularizedHeatLimit M θ (Z k)
  have hY (k : ℕ) : (∀ᶠ i in atTop, Integrable (Y i k) (p i)) ∧
      Tendsto (fun i => ∫ X, ‖Y i k X-L k‖ ∂p i) atTop (𝓝 0) := by
    have hpos : 0 < (Z k).re := by dsimp [Z]; positivity
    simpa only [dist_eq_norm] using actual_wp_regularized_heat_limit_L1 W hGraph E hE T MI AC S M N
      gs ns hn θ hθ hRate (Z k) hpos
  have hAll : ∀ᶠ i in atTop, ∀ k ∈ f.support, Integrable (Y i k) (p i) := by
    rw [Finset.eventually_all]
    exact fun k _ => (hY k).1
  have hPoly (i : ℕ) (X : Ω i) : actualWpHeatPolynomial W hGraph E hE X t f/(ns i:ℝ) =
      ∑ k ∈ f.support, f.coeff k*(Y i k X).re := by
    rw [actualWpHeatPolynomial,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Y,Z,←Complex.ofReal_natCast,Complex.div_ofReal_re,mul_div_assoc]
  have hP : ∀ᶠ i in atTop, Integrable (fun X => actualWpHeatPolynomial W hGraph E hE X t f/(ns i:ℝ)) (p i) := by
    filter_upwards [hAll] with i hi
    simp_rw [hPoly i]
    exact integrable_finsetSum _ (fun k hk => (hi k hk).re.const_mul _)
  refine ⟨hP,?_⟩
  have hT : Tendsto (fun i => ∑ k ∈ f.support, |f.coeff k| *(∫ X, ‖Y i k X-L k‖ ∂p i)) atTop (𝓝 0) := by
    have h' := tendsto_finsetSum f.support (fun k _ => ((hY k).2).const_mul |f.coeff k|)
    simpa only [mul_zero,Finset.sum_const_zero] using h'
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ hT
  filter_upwards [hAll,hP,hn.eventually_ge_atTop 3] with i hi hpi hni
  let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hpolyInt : Integrable
      (fun X => |actualWpHeatPolynomial W hGraph E hE X t f/(ns i:ℝ)-wpHeatPolynomialLimit M θ t f|) (p i) :=
    (hpi.sub (integrable_const _)).abs
  have herrInt (k : ℕ) (hk : k∈f.support) :
      Integrable (fun X => |f.coeff k| *‖Y i k X-L k‖) (p i) :=
    ((hi k hk).sub (integrable_const _)).norm.const_mul _
  have hsum : Integrable (fun X => ∑ k ∈ f.support, |f.coeff k| *‖Y i k X-L k‖) (p i) :=
    integrable_finsetSum _ herrInt
  have hb := integral_mono hpolyInt hsum (fun X => by
    change |actualWpHeatPolynomial W hGraph E hE X t f/(ns i:ℝ)-wpHeatPolynomialLimit M θ t f| ≤
      ∑ k ∈ f.support, |f.coeff k| *‖Y i k X-L k‖
    rw [hPoly i X,wpHeatPolynomialLimit,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [←mul_sub,abs_mul,←Complex.sub_re]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
  change (∫ X, |actualWpHeatPolynomial W hGraph E hE X t f/(ns i:ℝ)-wpHeatPolynomialLimit M θ t f| ∂p i) ≤ _
  rw [integral_finsetSum _ herrInt] at hb
  simpa only [integral_const_mul] using hb

private def compactHeatApproxPoly (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) (j : ℕ) : ℝ[X] :=
  (compact_energy_heat_weighted_polynomial F 1 (1/((j:ℝ)+1)) (by positivity)).choose

private theorem compactHeatApproxPoly_spec (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) (j : ℕ) :
    ∀ x : ℝ≥0, |F x - Real.exp (-1*(x:ℝ))*(compactHeatApproxPoly F j).eval (Real.exp (-(x:ℝ)))| ≤
      (1/((j:ℝ)+1))*Real.exp (-1*(x:ℝ)) :=
  (compact_energy_heat_weighted_polynomial F 1 (1/((j:ℝ)+1)) (by positivity)).choose_spec

include T AC MI N hn hθ hRate in
private theorem actual_wp_signed_compact_limit_exists (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    ∃ L : ℝ,
      Tendsto (fun j => wpHeatPolynomialLimit M θ 1 (compactHeatApproxPoly F j)) atTop (𝓝 L) ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)-L| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let Z (i : ℕ) (X : Ω i) := actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)
  let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let Pj := compactHeatApproxPoly F
  have hPj := compactHeatApproxPoly_spec F
  let Y (j i : ℕ) (X : Ω i) := actualWpHeatPolynomial W hGraph E hE X 1 (Pj j)/(ns i:ℝ)
  let L (j : ℕ) := wpHeatPolynomialLimit M θ 1 (Pj j)
  have hY (j : ℕ) : (∀ᶠ i in atTop, Integrable (Y j i) (p i)) ∧
      Tendsto (fun i => ∫ X, |Y j i X-L j| ∂p i) atTop (𝓝 0) :=
    actual_wp_heat_polynomial_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate 1 one_pos (Pj j)
  obtain ⟨C,hC,hEnv⟩ := actual_wp_regularized_heat_expected_envelope W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate 1 one_pos
  let K := heatVariationConstant 1*(2*Real.pi*(2*(θ+1)+1))
  have hK : 0 ≤ K := by dsimp [K]; positivity [heatVariationConstant_pos 1]
  let error (j : ℕ) := ε j*(C+K)
  have hErr : Tendsto error atTop (𝓝 0) := by
    simpa only [error,zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0)).mul_const (C+K)
  have hN := hn.eventually_ge_atTop 3
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (p i) := by
    filter_upwards [hN] with i hi
    exact positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hR := hRate.eventually_le_const (show θ < θ+1 by linarith)
  have happ (j : ℕ) : ∀ᶠ i in atTop, Integrable (Z i) (p i) ∧ Integrable (Y j i) (p i) ∧
      (∫ X, |Z i X-Y j i X| ∂p i) ≤ error j := by
    filter_upwards [hP,hN,hR,hEnv,(hY j).1] with i hiP hiN hiR hiEnv hiY
    let _ := hiP
    obtain ⟨D,hD,hDC,hDB⟩ := hiEnv
    have hnR : 0 < (ns i:ℝ) := by exact_mod_cast (by omega : 0 < ns i)
    have hErrX (X : Ω i) : |Z i X-Y j i X| ≤ ε j*(D X+K) := by
      have he := actual_wp_compact_heat_polynomial_error W hGraph E hE X F 1
        (ε j) one_pos (hε j).le (Pj j) (hPj j)
      have hd := (Complex.re_le_norm (actualWpRegularizedHeat W hGraph E hE X 1/(ns i:ℂ))).trans
        (hDB X 1 (by norm_num))
      rw [←Complex.ofReal_natCast,Complex.div_ofReal_re] at hd
      have htop : 2*(gs i:ℝ)+(ns i:ℝ) ≤ (2*(θ+1)+1)*(ns i:ℝ) := by
        linarith [(div_le_iff₀ hnR).mp hiR]
      have hTop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htop (show 0 ≤ 2*Real.pi by positivity))
        (heatVariationConstant_pos 1).le
      change |actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) -
        actualWpHeatPolynomial W hGraph E hE X 1 (Pj j)/(ns i:ℝ)| ≤ _
      rw [←sub_div,abs_div,abs_of_pos hnR]
      apply (div_le_iff₀ hnR).mpr
      refine he.trans ?_
      calc
        _ ≤ ε j*(D X*(ns i:ℝ)+heatVariationConstant 1*(2*Real.pi*((2*(θ+1)+1)*(ns i:ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add ((div_le_iff₀ hnR).mp hd) hTop) (hε j).le
        _ = _ := by unfold K; ring
    have hDb : Integrable (fun X : Ω i => ε j*(D X+K)) (p i) :=
      (hD.add (integrable_const K)).const_mul (ε j)
    have hZ : Integrable (Z i) (p i) := by
      have hm := (actual_wp_compact_signed_measurable W hGraph E hE T AC (g:=gs i) (n:=ns i) F).div_const (ns i:ℝ)
      apply (hiY.norm.add hDb).mono' hm.aestronglyMeasurable
      apply ae_of_all
      intro X
      change ‖Z i X‖ ≤ ‖Y j i X‖+ε j*(D X+K)
      simp only [Real.norm_eq_abs]
      have hh := abs_add_le (Z i X-Y j i X) (Y j i X)
      rw [sub_add_cancel] at hh
      exact hh.trans (by linarith [hErrX X])
    refine ⟨hZ,hiY,?_⟩
    have hInt : Integrable (fun X => |Z i X-Y j i X|) (p i) := (hZ.sub hiY).abs
    have hh := integral_mono hInt hDb hErrX
    rw [integral_const_mul,integral_add hD (integrable_const K)] at hh
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hDC (show K ≤ K from le_rfl)) (hε j).le)
  have hApprox (j : ℕ) (η : ℝ) (hη : 0 < η) : ∀ᶠ i in atTop,
      Integrable (Z i) (p i) ∧ (∫ X, |Z i X-L j| ∂p i) ≤ error j+η := by
    apply eventual_constant_approximation p Z (Y j) (L j) (error j) (fun _ => 0) tendsto_const_nhds
      (hY j).2 _ hP η hη
    simpa only [add_zero] using happ j
  obtain ⟨-,ell,hLL,hI,hL⟩ := constants_cauchy_and_L1_limit p Z hP L error hErr hApprox
  exact ⟨ell,hLL,hI,hL⟩

/-- Canonical value of each signed compact limit. Its defining heat
polynomials and their limits depend only on the paper's density parameter. -/
def wpCompactSignedLimit (M : HuangBorderedModuliFamily.{u,v,w} G) (θ : ℝ)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) : ℝ := by
  classical
  exact if h : ∃ L : ℝ,
      Tendsto (fun j => wpHeatPolynomialLimit M θ 1 (compactHeatApproxPoly F j)) atTop (𝓝 L)
    then h.choose else 0

include T AC MI N hn hθ hRate in
/-- Deterministic common limiting values for the signed compact energy
pairings, proven on the original WP source at every admissible sequence. -/
theorem actual_wp_signed_compact_canonical_L1 (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)-wpCompactSignedLimit M θ F|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨L,hcut,hI,hL⟩ := actual_wp_signed_compact_limit_exists W hGraph E hE T AC MI S M N
    gs ns hn θ hθ hRate F
  have he : ∃ L : ℝ, Tendsto (fun j => wpHeatPolynomialLimit M θ 1 (compactHeatApproxPoly F j))
    atTop (𝓝 L) := ⟨L,hcut⟩
  refine ⟨hI,?_⟩
  rw [wpCompactSignedLimit,dite_eq_left he,tendsto_nhds_unique he.choose_spec hcut]
  exact hL

include T AC MI N hn hθ hRate in
theorem actual_wp_signed_compact_scalar_L1 (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    ∃ L : ℝ,
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |actualWpCompactSigned W hGraph E hE X F / (ns i:ℝ)-L| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) :=
  ⟨wpCompactSignedLimit M θ F,actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N
    gs ns hn θ hθ hRate F⟩

end WP.V5.Stage1.RegularizedHeat
