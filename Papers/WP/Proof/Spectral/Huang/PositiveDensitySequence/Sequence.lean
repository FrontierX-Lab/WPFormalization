import Papers.WP.Proof.Spectral.Huang.PositiveDensitySequence.Cutoff

/-! The literal fixed-Q orbital values are independent of the auxiliary
support length, hence the actual spectral limit is independent of every
admissible genus/cusp sequence with the SAME positive density. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensitySequence
open WP.External WP.V5.Local.WPSource CriticalMeanProof PositiveDensityLimit PositiveDensityRadon
open MeasureTheory Set Filter Real
open scoped _root_.Topology

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- Arbitrary finite prefixes, rates and cusp allocations are allowed.
The equality is proved through common literal Omega approximants, without
a universal spectral limit/measure or sequence-independence assumption. -/
theorem multiplier_value_sequence_independent
    (gs1 ns1 gs2 ns2 : ℕ → ℕ) (hg1 : Tendsto gs1 atTop atTop) (hg2 : Tendsto gs2 atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd1 : Tendsto (fun i => (ns1 i : ℝ)/(gs1 i : ℝ)) atTop (𝓝 lam))
    (hd2 : Tendsto (fun i => (ns2 i : ℝ)/(gs2 i : ℝ)) atTop (𝓝 lam))
    (hOrb1 : actualOrbitalL1Target G H A gs1 ns1 lam)
    (hOrb2 : actualOrbitalL1Target G H A gs2 ns2 lam)
    (b : HuangBump) (phi : MultiplierTest) :
    multiplierValue S b gs1 ns1 phi=multiplierValue S b gs2 ns2 phi := by
  obtain ⟨d1,_hc1,m1,hv1,hi1,hl1⟩ := actual_smooth_spectral_Cauchy_of_orbital_L1 G H A B W S RH D
    gs1 ns1 hg1 lam hlam hd1 hOrb1 b phi (multiplier_test_exceptional phi)
  obtain ⟨d2,_hc2,m2,hv2,hi2,hl2⟩ := actual_smooth_spectral_Cauchy_of_orbital_L1 G H A B W S RH D
    gs2 ns2 hg2 lam hlam hd2 hOrb2 b phi (multiplier_test_exceptional phi)
  change Tendsto (approximationValue G H A b d1 lam phi) atTop (𝓝 m1) at hv1
  change Tendsto (approximationValue G H A b d2 lam phi) atTop (𝓝 m2) at hv2
  have hv2' : Tendsto (approximationValue G H A b d1 lam phi) atTop (𝓝 m2) :=
    hv2.congr (fun Q => approximation_value_cutoff_independent G H A b d2 d1 lam phi Q)
  have hm12 : m1=m2 := tendsto_nhds_unique hv1 hv2'
  have hm1 : multiplierValue S b gs1 ns1 phi=m1 :=
    (expectation_tendsto_of_L1 (fun i => wpProbability G (gs1 i) (ns1 i)) _
      (eventual_actual_wp_probability G gs1 ns1 hg1 lam hlam hd1) hi1 m1 hl1).limUnder_eq
  have hm2 : multiplierValue S b gs2 ns2 phi=m2 :=
    (expectation_tendsto_of_L1 (fun i => wpProbability G (gs2 i) (ns2 i)) _
      (eventual_actual_wp_probability G gs2 ns2 hg2 lam hlam hd2) hi2 m2 hl2).limUnder_eq
  exact hm1.trans (hm12.trans hm2.symm)

/-- One and the SAME unique Radon multiplier measure is the actual smooth
spectral L1 limit along BOTH arbitrary positive-density sequences. -/
theorem source_actual_unique_common_multiplier_measure
    (gs1 ns1 gs2 ns2 : ℕ → ℕ) (hg1 : Tendsto gs1 atTop atTop) (hg2 : Tendsto gs2 atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd1 : Tendsto (fun i => (ns1 i : ℝ)/(gs1 i : ℝ)) atTop (𝓝 lam))
    (hd2 : Tendsto (fun i => (ns2 i : ℝ)/(gs2 i : ℝ)) atTop (𝓝 lam))
    (hOrb1 : actualOrbitalL1Target G H A gs1 ns1 lam)
    (hOrb2 : actualOrbitalL1Target G H A gs2 ns2 lam) (b : HuangBump) :
    ∃! mu : Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,
        ((∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs1 ns1 phi) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs1 i) (ns1 i) (fun _ => 0),
          |exceptionalStatistic S b X phi/(gs1 i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
          ∂wpProbability G (gs1 i) (ns1 i)) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs2 i) (ns2 i) (fun _ => 0),
          |exceptionalStatistic S b X phi/(gs2 i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
          ∂wpProbability G (gs2 i) (ns2 i)) atTop (𝓝 0) := by
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := source_actual_multiplier_radon_L1_exists G H A S RH B W D
    gs1 ns1 hg1 lam hlam hd1 hOrb1 b
  refine ⟨mu,⟨hmu,hmuLocal,?_⟩,?_⟩
  · intro phi
    have heq := multiplier_value_sequence_independent G H A S RH B W D
      gs1 ns1 gs2 ns2 hg1 hg2 lam hlam hd1 hd2 hOrb1 hOrb2 b phi
    have h2 := actual_expectation_tendsto_multiplier_value G H A S RH B W D
      gs2 ns2 hg2 lam hlam hd2 hOrb2 b phi
    refine ⟨(hmuTest phi).1,(hmuTest phi).2.2,?_⟩
    rw [(hmuTest phi).1,heq]
    exact h2.2.2
  · intro nu hnu
    let : IsLocallyFiniteMeasure mu := hmuLocal
    let : IsLocallyFiniteMeasure nu := hnu.2.1
    apply locally_finite_measure_eq_of_multiplier_tests nu mu
    intro phi
    exact (hnu.2.2 phi).1.trans (hmuTest phi).1.symm

end WP.V5.Spectral.PositiveDensitySequence
