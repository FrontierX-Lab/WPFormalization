import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedCompactWpL1

/-! One canonical linear functional collects all compact energy limits of
(19.11), independently of the realizing sequence. -/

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
open scoped _root_.Topology CompactlySupported MatrixGroups UpperHalfPlane ENNReal NNReal Polynomial

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- The literal same-surface signed functional is linear in compact energy
coordinates. On the finite unstable prefix the zero extension is linear. -/
def actualWpCompactSignedLinear {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    C_c(ℝ≥0,ℝ) →ₗ[ℝ] ℝ where
  toFun := actualWpCompactSigned W hGraph E hE X
  map_add' F K := by
    by_cases hs : WP.Stable g n
    · let l := sourceLift W g n hs X
      let C := (literalCuspData W hGraph).atlas g n hs X
      let e := E g n hs X
      let hg := hGraph g n hs X
      let he := hE g n hs X
      have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
      let μ := actualNNRealPair l.group C e hg he hf
      simp only [actualWpCompactSigned,dite_eq_left hs]
      change (∫ x, F x+K x ∂μ.1.toMeasure)-(∫ x, F x+K x ∂μ.2.toMeasure) =
        ((∫ x, F x ∂μ.1.toMeasure)-(∫ x, F x ∂μ.2.toMeasure))+
          ((∫ x, K x ∂μ.1.toMeasure)-(∫ x, K x ∂μ.2.toMeasure))
      have hF (m : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) : Integrable (fun x => F x) m.toMeasure :=
        F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
      have hK (m : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) : Integrable (fun x => K x) m.toMeasure :=
        K.continuous.integrable_of_hasCompactSupport K.hasCompactSupport
      rw [integral_add (hF μ.1) (hK μ.1),integral_add (hF μ.2) (hK μ.2)]
      ring
    · simp only [actualWpCompactSigned,dite_eq_right hs,zero_add]
  map_smul' c F := by
    by_cases hs : WP.Stable g n
    · let l := sourceLift W g n hs X
      let C := (literalCuspData W hGraph).atlas g n hs X
      let e := E g n hs X
      let hg := hGraph g n hs X
      let he := hE g n hs X
      have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
      let μ := actualNNRealPair l.group C e hg he hf
      simp only [actualWpCompactSigned,dite_eq_left hs]
      change (∫ x, c*F x ∂μ.1.toMeasure)-(∫ x, c*F x ∂μ.2.toMeasure) =
        c*((∫ x, F x ∂μ.1.toMeasure)-(∫ x, F x ∂μ.2.toMeasure))
      rw [integral_const_mul,integral_const_mul,mul_sub]
    · simp only [actualWpCompactSigned,dite_eq_right hs,smul_zero]

variable (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
  (MI : MirzakhaniIntegration G H T)
  (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource S M)
  (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
  (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))

include T AC MI N hn hθ hRate in
theorem wp_compact_signed_expectation_tendsto (F : C_c(ℝ≥0,ℝ)) :
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 (wpCompactSignedLimit M θ F)) := by
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [hn.eventually_ge_atTop 3] with i hi
    exact positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  obtain ⟨hI,hL⟩ := actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F
  exact expectation_tendsto_of_L1 (fun i => wpProbability G (gs i) (ns i)) _ hP hI _ hL

include T AC MI N hn hθ hRate in
/-- The canonical limits form one real linear functional, with values
independent of the admissible WP sequence used to prove linearity. -/
def wpCompactSignedLimitLinear : C_c(ℝ≥0,ℝ) →ₗ[ℝ] ℝ where
  toFun := wpCompactSignedLimit M θ
  map_add' F K := by
    have hF := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F
    have hK := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate K
    have hSum := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate (F+K)
    have hI (f : C_c(ℝ≥0,ℝ)) := (actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI S M N
      gs ns hn θ hθ hRate f).1
    apply tendsto_nhds_unique hSum
    apply (hF.add hK).congr'
    filter_upwards [hI F,hI K] with i hiF hiK
    have he (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
        actualWpCompactSigned W hGraph E hE X (F+K)/(ns i:ℝ) =
          actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ)+actualWpCompactSigned W hGraph E hE X K/(ns i:ℝ) := by
      change actualWpCompactSignedLinear W hGraph E hE X (F+K)/(ns i:ℝ) = _
      rw [map_add,add_div]
      rfl
    simp_rw [he]
    exact (integral_add hiF hiK).symm
  map_smul' c F := by
    have hF := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F
    have hSum := wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate (c • F)
    apply tendsto_nhds_unique hSum
    apply (hF.const_mul c).congr'
    apply Eventually.of_forall
    intro i
    have he (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
        actualWpCompactSigned W hGraph E hE X (c • F)/(ns i:ℝ) =
          c*(actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ)) := by
      change actualWpCompactSignedLinear W hGraph E hE X (c • F)/(ns i:ℝ) = _
      rw [map_smul,smul_eq_mul,mul_div_assoc]
      rfl
    simp_rw [he]
    exact (integral_const_mul _ _).symm

end WP.V5.Stage1.RegularizedHeat
