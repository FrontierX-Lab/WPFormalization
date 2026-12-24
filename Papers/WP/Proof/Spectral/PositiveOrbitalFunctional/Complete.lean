import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Literal

/-! OWN assembly of the full source Ω. The independent intrinsic ordinary
leaf is supplied by the sealed nonsimple source theorem, not a new premise.
No ambient orbital identity, desired Ω bound or carrier-record field occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.PositiveFunctional
open WP WP.External WP.V5.Spectral Set MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}

/-- Complete Ω finite/continuous statement at ANY supporting T/B of the
original even C_c^infinity test. All types/repetitions and ALL lambda>0 remain.
The finite comparison set is produced BEFORE all densities. -/
theorem positive_orbital_functional_finite_continuous
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) :
    (∀lam : ℝ,0<lam → IntegrableOn (SimpleFunctional.sourceIntegrand P G lam f) (Ioi (0 : ℝ))) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀(L : Fin k→ℝ)(hL : ∀i,0<L i),
      Integrable (fun X=>huangFillingOrbital (M.realize 0 a k hs L hL X) f T)
        (G.wpMeasure 0 (a+k) (carrierBoundaryLengths a L))) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
      Measurable (fun L : Fin k→ℝ=>NonsimpleFunctional.rawFibre M a k hs L f T)) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀lam : ℝ,0<lam →
      Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre M a k hs L f T*
        NonsimpleFunctional.capWeight P G lam L) volume) ∧
    (∃s : Finset (ℕ×ℕ),∀lam : ℝ,0<lam →
      ∀q∉s,NonsimpleFunctional.typeContribution M q lam f T=0) ∧
    (∀lam : ℝ,0<lam → HasSum
      (fun q : ℕ×ℕ=>NonsimpleFunctional.typeContribution M q lam f T)
      (NonsimpleFunctional.nonsimpleFunctional M lam f T)) ∧
    ContinuousOn (fun lam : ℝ=>orbitalFunctional M lam f T) (Ioi (0 : ℝ)) ∧
    (∀a b : ℝ,0<a → UniformContinuousOn
      (fun lam : ℝ=>orbitalFunctional M lam f T) (Icc a b)) := by
  obtain ⟨hsi,hsc,_hsuc⟩ :=
    SimpleFunctional.simple_functional_finite_continuous P G f hsmooth hcompact heven
  obtain ⟨hwpi,hnm,hni,hnfinite,hnsum,hnc,_hnuc⟩ :=
    NonsimpleFunctional.nonsimple_functional_finite_continuous_source M W0 Slices N f T B hf
  have hfull : ContinuousOn (fun lam : ℝ=>orbitalFunctional M lam f T) (Ioi (0 : ℝ)) :=
    hsc.add hnc
  exact ⟨hsi,hwpi,hnm,hni,hnfinite,hnsum,hfull,fun a b ha=>
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hfull.mono (fun _ h=>ha.trans_le h.1))⟩

/-- Original source input alone suffices: support T and bound B are
PRODUCED before all lambda, and the literal total Ω is independent of them. -/
theorem positive_orbital_functional_smooth_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f) :
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      (∀lam : ℝ,0<lam → IntegrableOn (SimpleFunctional.sourceIntegrand P G lam f) (Ioi (0 : ℝ))) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀(L : Fin k→ℝ)(hL : ∀i,0<L i),
        Integrable (fun X=>huangFillingOrbital (M.realize 0 a k hs L hL X) f T)
          (G.wpMeasure 0 (a+k) (carrierBoundaryLengths a L))) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
        Measurable (fun L : Fin k→ℝ=>NonsimpleFunctional.rawFibre M a k hs L f T)) ∧
      (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀lam : ℝ,0<lam →
        Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre M a k hs L f T*
          NonsimpleFunctional.capWeight P G lam L) volume) ∧
      (∃s : Finset (ℕ×ℕ),∀lam : ℝ,0<lam →
        ∀q∉s,NonsimpleFunctional.typeContribution M q lam f T=0) ∧
      (∀lam : ℝ,0<lam → HasSum
        (fun q : ℕ×ℕ=>NonsimpleFunctional.typeContribution M q lam f T)
        (NonsimpleFunctional.nonsimpleFunctional M lam f T)) ∧
      ContinuousOn (fun lam : ℝ=>orbitalFunctional M lam f T) (Ioi (0 : ℝ)) ∧
      (∀a b : ℝ,0<a → UniformContinuousOn
        (fun lam : ℝ=>orbitalFunctional M lam f T) (Icc a b)) := by
  obtain ⟨T,B,hT,hB,hf,_hnsum,_hncont,_hnuc⟩ :=
    NonsimpleFunctional.nonsimple_functional_smooth_source M W0 Slices N f hsmooth hcompact heven
  obtain ⟨hsi,hwpi,hnmeas,hni,hnfinite,hnsum,hcont,huc⟩ :=
    positive_orbital_functional_finite_continuous M W0 Slices N f hsmooth hcompact heven T B hf
  exact ⟨T,B,hT,hB,hf,hsi,hwpi,hnmeas,hni,hnfinite,hnsum,hcont,huc⟩

end WP.V5.Stage1.PositiveFunctional
