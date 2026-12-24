import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Nonsimple
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Simple
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Literal

/-! The original λ^{-1}Ω_λ→Ω_∞ clause, for the SAME actual source and the
original even compact smooth test. Only existing approved ordinary inputs
are applied; no limit/concentration/spectral conclusion is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.V5.Spectral Set Filter MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}

/-- Every integral and the full original type series defining Ω_∞ is
well defined under the ordinary SAME-source identification. -/
theorem critical_functional_finite_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) :
    IntegrableOn (criticalSimpleIntegrand P G f) (Ioi (0 : ℝ)) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
      Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre M a k hs L f T*
        criticalCapWeight P G L) volume) ∧
    HasSum (fun q : ℕ×ℕ=>criticalTypeContribution M q f T) (criticalNonsimpleFunctional M f T) ∧
    (∃s : Finset (ℕ×ℕ),∀q∉s,criticalTypeContribution M q f T=0) := by
  have hr:=NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
  exact ⟨critical_simple_integrable P G f hsmooth hcompact heven,
    fun a k hs hk=>critical_weighted_integrable M hr a k hs hk f T B hf,
    criticalNonsimple_hasSum M hr f T B hf,
    ⟨NonsimpleFunctional.finiteTypeSet T,fun q hq=>criticalTypeContribution_zero_off_finite M hr f T B hf q hq⟩⟩

/-- COMPLETE original scalar endpoint, including both physical terms, all
stable planar types and a=0. No genus restriction, density cutoff or rate
is added to this fixed-test λ→∞ statement. -/
theorem cusp_dominated_functional
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) :
    Tendsto (fun lam : ℝ=>lam⁻¹*PositiveFunctional.orbitalFunctional M lam f T) atTop
      (𝓝 (criticalOrbitalFunctional M f T)) := by
  have hr:=NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
  have ht:=(simple_div_tendsto P G f hsmooth hcompact heven).add
    (nonsimple_div_tendsto M hr f T B hf)
  unfold criticalOrbitalFunctional
  apply ht.congr'
  exact Eventually.of_forall (fun lam=>by unfold PositiveFunctional.orbitalFunctional;ring)

/-- Original f∈C_c^infinity even input: support witnesses are produced before
the density parameter, and Literal proves their choice immaterial for both
Ω_λ and Ω_∞. No expected/count/spectral or desired-limit premise occurs. -/
theorem cusp_dominated_functional_smooth_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f) :
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      IntegrableOn (criticalSimpleIntegrand P G f) (Ioi (0 : ℝ)) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
        Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre M a k hs L f T*
          criticalCapWeight P G L) volume) ∧
      HasSum (fun q : ℕ×ℕ=>criticalTypeContribution M q f T) (criticalNonsimpleFunctional M f T) ∧
      (∃s : Finset (ℕ×ℕ),∀q∉s,criticalTypeContribution M q f T=0) ∧
      Tendsto (fun lam : ℝ=>lam⁻¹*PositiveFunctional.orbitalFunctional M lam f T) atTop
        (𝓝 (criticalOrbitalFunctional M f T)) := by
  obtain ⟨T,B,hT,hB,hf,_hfinite⟩:=
    PositiveFunctional.positive_orbital_functional_smooth_source M W0 Slices N f hsmooth hcompact heven
  obtain ⟨hs,hn,hss,hfin⟩:=critical_functional_finite_source M W0 Slices N f hsmooth hcompact heven T B hf
  exact ⟨T,B,hT,hB,hf,hs,hn,hss,hfin,
    cusp_dominated_functional M W0 Slices N f hsmooth hcompact heven T B hf⟩

end WP.V5.Stage1.OrbitalEndpoint
