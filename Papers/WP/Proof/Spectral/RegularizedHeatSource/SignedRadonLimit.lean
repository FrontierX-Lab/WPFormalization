import Papers.WP.Proof.Spectral.RegularizedHeatSource.WeightedJordanMeans
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSignedFunctional
import Papers.WP.Proof.Probability.RealIntegralBind

/-! The canonical compact energy limiting functional has an actual signed
Radon representative. The (V.13) WP tightness is used on the original
energy axis, so there is no compactification atom to remove. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

private theorem weighted_jordan_unweight_pairing {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0<t) (F : C_c(ℝ≥0,ℝ)) :
    let s := actualWpWeightedSigned W hGraph E hE X t ht
    ((∫ x, weightedCompactTest (-t) F x ∂jordanSide s true) -
      (∫ x, weightedCompactTest (-t) F x ∂jordanSide s false)) = actualWpCompactSigned W hGraph E hE X F := by
  dsimp only
  by_cases hs : WP.Stable g n
  · let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let e := E g n hs X
    let hg := hGraph g n hs X
    let he := hE g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    let μ := actualNNRealPair l.group C e hg he hf
    have hh := actualNNReal_heat_integrable l.group C e hg he hf (t:ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ.1.toMeasure := by
      simpa only [real_heat_norm] using hh.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t*(x:ℝ))) μ.2.toMeasure := by
      simpa only [real_heat_norm] using hh.2.norm
    let s := weightedSigned μ t hp hn
    let J := s.toJordanDecomposition
    let V := weightedCompactTest (-t) F
    have hI (m : Measure ℝ≥0) [IsFiniteMeasure m] : m.toSignedMeasure.Integrable (fun x => V x) := by
      change Integrable (fun x => V x) m.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport
    have hJ : J.posPart.toSignedMeasure-J.negPart.toSignedMeasure = s :=
      s.toSignedMeasure_toJordanDecomposition
    have hInt := weightedSigned_pairing μ t hp hn V
    rw [show weightedCompactTest t V=F from weightedCompactTest_inverse t F] at hInt
    change (∫ᵛ x, V x ∂<•s) = _ at hInt
    rw [←hJ,VectorMeasure.integral_sub_vectorMeasure (hI J.posPart) (hI J.negPart),
      VectorMeasure.integral_toSignedMeasure,VectorMeasure.integral_toSignedMeasure] at hInt
    simp only [actualWpWeightedSigned,actualWpCompactSigned,dite_eq_left hs,jordanSide,
      ite_true,Bool.false_eq_true,ite_false]
    change (∫ x, V x ∂J.posPart)-(∫ x, V x ∂J.negPart) =
      WP.Probability.radonDifferencePairing ℝ≥0 μ F
    exact hInt
  · simp only [actualWpWeightedSigned,actualWpCompactSigned,dite_eq_right hs,jordanSide,
      ite_true,Bool.false_eq_true,ite_false,SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart,JordanDecomposition.zero_negPart,integral_zero_measure,sub_self]

/-- The deterministic weighted Jordan means give the true signed compact
WP expectation after inverse weighting of the same test. -/
theorem wp_mean_weighted_jordan_pairing
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    (g n : ℕ) (hn : 0<n) (t : ℝ) (ht : 0<t)
    (hfin : ∀ pos, IsFiniteMeasure (wpMeanWeightedJordan W hGraph E hE g n t ht pos))
    (F : C_c(ℝ≥0,ℝ)) :
    ((∫ x, weightedCompactTest (-t) F x ∂wpMeanWeightedJordan W hGraph E hE g n t ht true) -
      (∫ x, weightedCompactTest (-t) F x ∂wpMeanWeightedJordan W hGraph E hE g n t ht false)) =
      ∫ X, actualWpCompactSigned W hGraph E hE X F/(n:ℝ) ∂wpProbability G g n := by
  let V := weightedCompactTest (-t) F
  let q := wpProbability G g n
  let κ (pos : Bool) (X : G.Moduli g n (fun _ => 0)) :=
    ((n:ℝ≥0∞)⁻¹) • jordanSide (actualWpWeightedSigned W hGraph E hE X t ht) pos
  have hBind (pos : Bool) : Integrable (fun X => ∫ x, V x ∂κ pos X) q ∧
      (∫ x, V x ∂wpMeanWeightedJordan W hGraph E hE g n t ht pos) =
        (∫ X, ∫ x, V x ∂κ pos X ∂q) := by
    have hMean : wpMeanWeightedJordan W hGraph E hE g n t ht pos = q.bind (κ pos) :=
      wpMeanWeightedJordan_eq_signed W hGraph E hE g n t ht pos
    let : IsFiniteMeasure (q.bind (κ pos)) := hMean ▸ hfin pos
    rw [hMean]
    have hi : Integrable (fun x => V x) (q.bind (κ pos)) := V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport
    refine WP.Probability.real_integral_bind_of_integrable q (κ pos)
      (source_normalized_jordan_measurable W hGraph E hE T AC g n t ht pos) V V.continuous.stronglyMeasurable hi ?_
    intro X
    let : IsFiniteMeasure (κ pos X) := by
      constructor
      simp only [κ,Measure.smul_apply,smul_eq_mul]
      apply lt_top_iff_ne_top.mpr
      refine ENNReal.mul_ne_top (by simp [hn.ne']) ?_
      unfold jordanSide
      split_ifs <;> exact measure_ne_top _ _
    exact V.continuous.integrable_of_hasCompactSupport V.hasCompactSupport
  rw [(hBind true).2,(hBind false).2,←integral_sub (hBind true).1 (hBind false).1]
  apply integral_congr_ae
  apply ae_of_all
  intro X
  change ((∫ x, V x ∂κ true X)-(∫ x, V x ∂κ false X)) = _
  rw [show κ true X = _ from rfl,show κ false X = _ from rfl]
  unfold κ
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp only [smul_eq_mul]
  have hh := weighted_jordan_unweight_pairing W hGraph E hE X t ht F
  dsimp only at hh
  change (n:ℝ)⁻¹*(∫ x, V x ∂jordanSide _ true)-(n:ℝ)⁻¹*(∫ x, V x ∂jordanSide _ false) = _
  rw [←mul_sub,hh]
  ring

def unweight_finite_radon (μ : FiniteMeasure ℝ≥0) (t : ℝ) : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0 :=
  let ν := weightedMeasure μ.toMeasure (-t)
  letI : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  ⟨ν,inferInstance,inferInstance⟩

include hGraph E hE in
/-- The same compact-test limit is represented by unweighting two finite
measures for every positive starting heat time. -/
theorem actual_wp_signed_limit_representative
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0<t) :
    ∃ (ν : Bool → FiniteMeasure ℝ≥0),
      ∀ F : C_c(ℝ≥0,ℝ), WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
        (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
          ⟨unweight_finite_radon (ν true) t,unweight_finite_radon (ν false) t⟩) F =
        wpCompactSignedLimit M θ F := by
  obtain ⟨N₀,l,m,ν,hl,hm,hν⟩ := actual_wp_mean_weighted_jordan_joint_limit W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  let σ := WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
    ⟨unweight_finite_radon (ν true) t,unweight_finite_radon (ν false) t⟩
  have hPair (F : C_c(ℝ≥0,ℝ)) :
      WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F = wpCompactSignedLimit M θ F := by
    let V := weightedCompactTest (-t) F
    let E₀ (i : ℕ) := ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) ∂wpProbability G (gs i) (ns i)
    have hTest (pos : Bool) : Tendsto (fun j => ∫ x, V x ∂(m pos j).toMeasure) (l:Filter ℕ)
        (𝓝 (∫ x, V x ∂(ν pos).toMeasure)) :=
      (FiniteMeasure.continuous_integral_boundedContinuousFunction V.toBoundedContinuousFunction).continuousAt.tendsto.comp (hν pos)
    have hshift : Tendsto (fun j : ℕ => N₀+j) (l:Filter ℕ) atTop := by
      apply Tendsto.mono_left _ hl
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat N₀
    have hLimE := (wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F).comp hshift
    have hPairE : (fun j => (∫ x, V x ∂(m true j).toMeasure)-(∫ x, V x ∂(m false j).toMeasure)) =ᶠ[l]
        (fun j => E₀ (N₀+j)) := by
      filter_upwards [(hn.comp hshift).eventually_ge_atTop 3] with j hj
      rw [hm true j,hm false j]
      change 3 ≤ ns (N₀+j) at hj
      apply wp_mean_weighted_jordan_pairing W hGraph E hE T AC _ _ (by omega) t ht _ F
      intro pos
      rw [←hm pos j]
      infer_instance
    have hR : (∫ x, V x ∂(ν true).toMeasure)-(∫ x, V x ∂(ν false).toMeasure) = wpCompactSignedLimit M θ F :=
      tendsto_nhds_unique (((hTest true).sub (hTest false)).congr' hPairE) hLimE
    change (∫ x, F x ∂weightedMeasure (ν true).toMeasure (-t))-
      (∫ x, F x ∂weightedMeasure (ν false).toMeasure (-t)) = _
    rw [weightedMeasure_integral,weightedMeasure_integral]
    exact hR
  exact ⟨ν,hPair⟩

/-- The literal compact energy law (19.11) holds with one unique actual
signed Radon limit. Its compact-test values depend only on the density. -/
theorem actual_wp_exists_unique_signed_radon_limit
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)) :
    ∃! σ : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0,
      ∀ F : C_c(ℝ≥0,ℝ), WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F = wpCompactSignedLimit M θ F ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) -
          WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨ν,hν⟩ := actual_wp_signed_limit_representative W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate 1 one_pos
  let σ := WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
    ⟨unweight_finite_radon (ν true) 1,unweight_finite_radon (ν false) 1⟩
  have hPair (F : C_c(ℝ≥0,ℝ)) :
      WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F = wpCompactSignedLimit M θ F := hν F
  refine ⟨σ,?_,?_⟩
  · intro F
    refine ⟨hPair F,?_⟩
    rw [hPair F]
    exact (actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F).2
  · intro τ hτ
    exact WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_ext τ σ (fun F => ((hτ F).1).trans (hPair F).symm)

end WP.V5.Stage1.RegularizedHeat
