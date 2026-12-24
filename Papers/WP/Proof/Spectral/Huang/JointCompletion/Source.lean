import Papers.WP.Proof.Spectral.Huang.JointCompletion.Statement
import Papers.WP.Proof.Spectral.Huang.AmbientCuspCharacterization.Source

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.JointCompletion
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof PhysicalEnergy PhysicalFamily CuspDominated
open AmbientPositive AmbientCuspCharacterization MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- Full conditional OWN joint completion. Every family/measure, law,
characterization, count budget and common constant is produced internally. -/
theorem actual_positive_cusp_spectra_and_uniform_low_tail
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    SpectralJointTarget A B W M D Top MI AC S RH hGraph b := by
  obtain ⟨nu,hFinite,hFiniteUnique⟩ := actual_positive_density_with_characterization
    A B W S RH hGraph M D Top MI AC b
  obtain ⟨nuTail,hFiniteTail,_hFiniteTailUnique⟩ :=
    AmbientPositiveLowTail.actual_positive_density_family_with_low_tail
      A B W S RH hGraph M D Top MI AC b
  have hTailEq : nuTail = nu := hFiniteUnique nuTail hFiniteTail.1
  subst nuTail
  obtain ⟨nuV,nuInf,hFiniteV,hActualInfV,hScale,hCuspChar⟩ :=
    actual_joint_endpoint_with_cusp_characterization A B W M D Top MI AC S RH hGraph b
  have hVeq : nuV = nu :=
    ambient_characterization_determines_family M b nuV nu hFiniteV.2.2 hFinite.2
  subst nuV
  obtain ⟨muInf,hInf,_hInfUnique⟩ :=
    WP.V5.AmbientZeroAtom.all_genus_joint_source_operator_measure_no_zero_atom
      A B W M D Top MI AC S RH hGraph b
  -- Identify the infinity witness on the ORIGINAL source anchor, not merely
  -- by comparing two existential statements or arbitrary selected models.
  let ga : ℕ → ℕ := fun i => i+3
  let na : ℕ → ℕ := fun i => (i+3)^2
  have hga : Tendsto ga atTop atTop := tendsto_add_atTop_nat 3
  have hna : Tendsto na atTop atTop := by
    apply tendsto_atTop_mono (fun i => show ga i ≤ na i from ?_) hga
    dsimp only [ga,na]
    nlinarith
  have hra : Tendsto (fun i => (ga i : ℝ)/(na i : ℝ)) atTop (𝓝 0) := by
    have he : (fun i => (ga i : ℝ)/(na i : ℝ)) = (fun i => 1/(ga i : ℝ)) := by
      funext i
      have hp : (ga i : ℝ) ≠ 0 := by dsimp [ga]; positivity
      dsimp only [ga,na] at *
      push_cast
      field_simp
    rw [he]
    exact (tendsto_natCast_atTop_atTop.comp hga).const_div_atTop 1
  have hsa (i : ℕ) : Stable (ga i) (na i) := by unfold Stable; dsimp [ga,na]; omega
  have hAnchor : CuspPhysicalLimitAt S ga na nuInf.toMeasure := by
    have h := hActualInfV ga na hna hra
    refine ⟨h.1,h.2.1,?_⟩
    intro F
    obtain ⟨hI,hL⟩ := h.2.2 F
    constructor
    · filter_upwards [hI] with i hi
      simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic
        S A RH B W hGraph] using hi (hsa i)
    · apply tendsto_order.2
      constructor
      · intro c hc
        exact Eventually.of_forall (fun i => hc.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
      · intro eps heps
        filter_upwards [hL eps heps] with i hi
        simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic
          S A RH B W hGraph] using hi (hsa i)
  have hInfEq : muInf = nuInf.toMeasure := hInf.1.1.2 nuInf.toMeasure hAnchor
  rw [hInfEq] at hInf
  refine ⟨nu,nuInf,hFinite,?_,hInf.1.1,hInf.1.2,hCuspChar,?_,hScale,
    ⟨hInf.2.1,hFiniteTail.2.1⟩,?_⟩
  · intro other hOther
    exact ambient_characterization_determines_family M b other nu hOther hFinite.2
  · intro other hOther
    exact cusp_characterization_unique M b other nuInf hOther hCuspChar
  obtain ⟨tCount,htCount,htCount4,hCount⟩ :=
    ActualLowMean.actual_uniform_low_energy_tail Top A AC B W hGraph S RH MI D.slices M D.native
  obtain ⟨tFinite,htFinite,htFinite4,hFiniteBound⟩ := hFiniteTail.2.2
  obtain ⟨CInf,tInf,hCInf,htInf,htInf4,hInfBound⟩ := hInf.2.2
  let t0 : ℝ := min tCount (min tFinite tInf)
  have ht0 : 0 < t0 := lt_min htCount (lt_min htFinite htInf)
  have ht0Count : t0 ≤ tCount := min_le_left _ _
  have ht0Finite : t0 ≤ tFinite := (min_le_right _ _).trans (min_le_left _ _)
  have ht0Inf : t0 ≤ tInf := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t0,ht0,ht0Count.trans_lt htCount4,?_⟩
  intro alpha ha
  obtain ⟨CCount,hCCount,n0,hCountAlpha⟩ := hCount alpha ha
  obtain ⟨CFinite,hCFinite,hFiniteAlpha⟩ := hFiniteBound alpha ha
  let C : ℝ := max CCount (max CFinite CInf)
  have hCCountLe : CCount ≤ C := le_max_left _ _
  have hCFiniteLe : CFinite ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCInfLe : CInf ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hCCount.trans_le hCCountLe,n0,?_,?_,?_⟩
  · intro g n hs hgn hn t ht htt
    have h := hCountAlpha g n hs hgn hn t ht (htt.trans ht0Count)
    have hdom : CCount*(n : ℝ)*Real.sqrt t ≤ C*(n : ℝ)*Real.sqrt t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCCountLe (Nat.cast_nonneg _)) (Real.sqrt_nonneg t)
    exact ⟨h.1,h.2.1,h.2.2.1.trans hdom,h.2.2.2.trans (ENNReal.ofReal_le_ofReal hdom)⟩
  · intro lam hlam t ht htt
    exact (hFiniteAlpha lam hlam t ht (htt.trans ht0Finite)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCFiniteLe (Real.sqrt_nonneg t)))
  · intro t ht htt
    exact (hInfBound t ht (htt.trans ht0Inf)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCInfLe (Real.sqrt_nonneg t)))

end WP.V5.Spectral.JointCompletion
