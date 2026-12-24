import Papers.WP.Proof.Spectral.ActualSignedIntegrals.LowSpectrum
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSignedFunctional
import Papers.WP.Proof.Spectral.Huang.JointCompletion.Source

/-! The canonical signed compact limit restricts to the original positive-
density and cusp-dominated low-energy laws on the same WP surfaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.JointCompletion
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PhysicalFamily WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- Literal stable-source decomposition below one quarter, including the
single unnormalized constant eigenfunction before passing to WP limits. -/
theorem actual_wp_compact_signed_below_quarter {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (F : C_c(ℝ≥0,ℝ))
    (hF : ∀ x : ℝ≥0, 1/4 ≤ (x:ℝ) → F x=0) :
    actualWpCompactSigned W hGraph E hE X F = F 0+
      ∫ e : ActualOperator.LowEnergy, F (Real.toNNReal e.val) ∂ActualOperator.lowEnergyMeasure
        (sourceLift W g n hs X).group (hGraph g n hs X) := by
  rw [actualWpCompactSigned,dite_eq_left hs]
  let l := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea l.group) := sourceLift_finiteArea W g n hs X
  exact actual_signed_regularized_below_quarter l.group (hGraph g n hs X) C (E g n hs X) (hE g n hs X)
    (source_lift_finite_area (A.model g n X).surface (hc g n X) l) F hF

include hGraph E hE in
/-- Canonical compact tests on the subquarter range identify the actual
signed limit with θ times the actual positive-density law, or the actual
cusp law at θ=0. Both lower measures have the proved zero atom deletion. -/
theorem canonical_signed_below_quarter_pairings
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S) (b : HuangBump) :
    ∃ (ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
      (νInf : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy),
      AmbientCharacterization M ν ∧ AmbientCuspCharacterization.CuspCharacterization M νInf ∧
      νInf.toMeasure {e | e.val=0} = 0 ∧ (∀ lam, (ν lam).toMeasure {e | e.val=0} = 0) ∧
      ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop) (θ : ℝ) (_hθ : 0 ≤ θ)
        (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
        (F : C_c(ℝ≥0,ℝ)) (_hF : ∀ x : ℝ≥0, 1/4 ≤ (x:ℝ) → F x=0)
        (_hFK : HasCompactSupport (fun e : ActualOperator.LowEnergy => F (Real.toNNReal e.val))),
        wpCompactSignedLimit M θ F =
          if h : 0<θ then
            θ*(∫ e : ActualOperator.LowEnergy, F (Real.toNNReal e.val)
              ∂(ν ⟨θ⁻¹,inv_pos.mpr h⟩).toMeasure)
          else (∫ e : ActualOperator.LowEnergy, F (Real.toNNReal e.val) ∂νInf.toMeasure) := by
  obtain ⟨ν,νInf,hPos,_,_,hCusp,hChar,_,_,hNoZero,_⟩ :=
    actual_positive_cusp_spectra_and_uniform_low_tail A SB W M D T MI AC S RH hGraph b
  refine ⟨ν,νInf,hPos.2,hChar,hNoZero.1,hNoZero.2,?_⟩
  intro gs ns hn θ hθ hRate F hF hFK
  let FL : C_c(ActualOperator.LowEnergy,ℝ) :=
    ⟨⟨fun e => F (Real.toNNReal e.val),F.continuous.comp
      (continuous_real_toNNReal.comp continuous_subtype_val)⟩,hFK⟩
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let L (i : ℕ) (X : Ω i) : ℝ := if hs : WP.Stable (gs i) (ns i) then
    ∫ e, FL e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
      (hGraph (gs i) (ns i) hs X) else 0
  let Q (i : ℕ) := ∫ X : Ω i, actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) ∂p i
  have hQ : Tendsto Q atTop (𝓝 (wpCompactSignedLimit M θ F)) :=
    wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI D.slices M D.native gs ns hn θ hθ hRate F
  have hs (i : ℕ) (hi : 3 ≤ ns i) : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  have hN := hn.eventually_ge_atTop 3
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (p i) := by
    filter_upwards [hN] with i hi
    exact positive_cusps_probability G _ _ (hs i hi) (by omega)
  have hF0 : Tendsto (fun i => F 0/(ns i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop _
  have hI (k : ℕ → ℕ) (ℓ : ℝ)
      (hi : ∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i), Integrable (fun X : Ω i =>
        (∫ e, FL e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
          (hGraph (gs i) (ns i) hs X))/(k i:ℝ)) (p i))
      (hlim : ∀ eps : ℝ, 0<eps → ∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
        (∫ X : Ω i, |(∫ e, FL e ∂ActualOperator.lowEnergyMeasure
          (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X))/(k i:ℝ)-ℓ| ∂p i) < eps) :
      (∀ᶠ i in atTop, Integrable (fun X => L i X/(k i:ℝ)) (p i)) ∧
        Tendsto (fun i => ∫ X, L i X/(k i:ℝ) ∂p i) atTop (𝓝 ℓ) := by
    have hLInt : ∀ᶠ i in atTop, Integrable (fun X => L i X/(k i:ℝ)) (p i) := by
      filter_upwards [hN,hi] with i hni hi
      simpa only [L,dite_eq_left (hs i hni)] using hi (hs i hni)
    refine ⟨hLInt,expectation_tendsto_of_L1 p _ hP hLInt ℓ ?_⟩
    apply tendsto_order.2
    refine ⟨fun z hz => Eventually.of_forall (fun i => hz.trans_le (integral_nonneg (fun x => abs_nonneg _))),?_⟩
    intro eps heps
    filter_upwards [hN,hlim eps heps] with i hni he
    simpa only [L,dite_eq_left (hs i hni)] using he (hs i hni)
  have hEq0 (i : ℕ) (hni : 3 ≤ ns i) (hi : Integrable (fun X => L i X/(ns i:ℝ)) (p i)) :
      Q i = F 0/(ns i:ℝ)+(∫ X : Ω i, L i X/(ns i:ℝ) ∂p i) := by
    let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G _ _ (hs i hni) (by omega)
    have he (X : Ω i) : actualWpCompactSigned W hGraph E hE X F = F 0+L i X := by
      unfold L
      rw [dite_eq_left (hs i hni)]
      change actualWpCompactSigned W hGraph E hE X F = F 0+
        ∫ e : ActualOperator.LowEnergy, F (Real.toNNReal e.val) ∂ActualOperator.lowEnergyMeasure
          (sourceLift W (gs i) (ns i) (hs i hni) X).group (hGraph (gs i) (ns i) (hs i hni) X)
      exact actual_wp_compact_signed_below_quarter W hGraph E hE (hs i hni) X F hF
    simp_rw [Q,he,add_div]
    rw [integral_add (integrable_const _) hi]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  by_cases hpos : 0 < θ
  · rw [dite_eq_left hpos]
    let lam : PositiveDensity := ⟨θ⁻¹,inv_pos.mpr hpos⟩
    let v := ∫ e, FL e ∂(ν lam).toMeasure
    have hGenusReal : Tendsto (fun i => (gs i : ℝ)) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by positivity : 0<θ/2)
      apply tendsto_atTop_mono' atTop ?_ h
      filter_upwards [hRate.eventually (Ici_mem_nhds (show θ/2<θ by linarith)),hN] with i hi hni
      have hp : 0 < (ns i:ℝ) := by exact_mod_cast (by omega : 0 < ns i)
      exact (le_div_iff₀ hp).mp hi
    have hg : Tendsto gs atTop atTop := tendsto_natCast_atTop_iff.mp hGenusReal
    have hInv : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val) := by
      simpa only [lam,inv_div] using hRate.inv₀ hpos.ne'
    have hh := hPos.1.2.1 lam gs ns hg hInv FL
    obtain ⟨hLg,hT⟩ := hI gs v hh.1 hh.2
    have he : ∀ᶠ i in atTop, ∀ X : Ω i,
        L i X/(ns i:ℝ) = ((gs i:ℝ)/(ns i:ℝ))*(L i X/(gs i:ℝ)) := by
      filter_upwards [hN,hg.eventually_ge_atTop 1] with i hni hgi X
      have hnz : (ns i:ℝ) ≠ 0 := by exact_mod_cast (by omega : ns i ≠ 0)
      have hgz : (gs i:ℝ) ≠ 0 := by exact_mod_cast (by omega : gs i ≠ 0)
      field_simp
    have htend := (hF0.add (hRate.mul hT)).congr' (show
      (fun i => F 0/(ns i:ℝ)+((gs i:ℝ)/(ns i:ℝ))*(∫ X, L i X/(gs i:ℝ) ∂p i)) =ᶠ[atTop] Q from by
      filter_upwards [hN,hLg,he] with i hni hLg hi
      have hin : Integrable (fun X => L i X/(ns i:ℝ)) (p i) :=
        (hLg.const_mul _).congr (ae_of_all _ (fun X => (hi X).symm))
      rw [hEq0 i hni hin]
      simp_rw [hi]
      rw [integral_const_mul])
    rw [zero_add] at htend
    exact tendsto_nhds_unique hQ htend
  · rw [dite_eq_right hpos]
    have hzero : θ = 0 := le_antisymm (le_of_not_gt hpos) hθ
    rw [hzero] at hRate
    have hh := (hCusp gs ns hn hRate).2.2 FL
    let v := ∫ e, FL e ∂νInf.toMeasure
    obtain ⟨hin,hT⟩ := hI ns v hh.1 hh.2
    have htend := (hF0.add hT).congr' (show
      (fun i => F 0/(ns i:ℝ)+(∫ X, L i X/(ns i:ℝ) ∂p i)) =ᶠ[atTop] Q from by
      filter_upwards [hN,hin] with i hni hi
      exact (hEq0 i hni hi).symm)
    rw [zero_add] at htend
    exact tendsto_nhds_unique hQ htend

end WP.V5.Stage1.RegularizedHeat
