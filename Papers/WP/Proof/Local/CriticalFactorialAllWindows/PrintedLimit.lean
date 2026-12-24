import Papers.WP.Proof.Local.CriticalFactorialAllWindows.Complete
import Papers.WP.Proof.Local.ParameterWindowLaw.ActualFactorial

/-! The parameter arm of Proposition W.7 on the actual finite-density and
critical group laws, uniformly over the original unit Borel tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set MeasureTheory Filter
open scoped Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CriticalAllWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup WP.V5.Local.InvariantLaw
open WP.V5.Local.HyperbolicLaw WP.V5.Local.Statements
open WP.V5.Local.AreaRootedBalls WP.V5.Local.PrimitiveRecovery WP.V5.Local.DoubleSurface
open WP.V5.Local.SpatialInversion WP.V5.Local.FactorialGroup
open WP.V5.Local.Factorial.TVProof WP.V5.RawFibre WP.V5.Local.BorderedWP WP.V5.RootLength

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W0)

include MI in
/-- First limit of Proposition W.7. The two endpoints use the same actual
source fibre, the original finite-density WP laws, and the literal critical
formula. All factorial orders have measure total-variation convergence.
Positive orders also satisfy the printed uniform scalar supremum limit. -/
theorem exists_actual_printed_parameter_factorial_limit_w7 (C : QuotientClassicalGeometry) :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((Slices.typeSource g n st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∃ (eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup) (theta : Measure SurfaceGroup),
        IsProbabilityMeasure theta ∧
        let α (ρ : Measure SurfaceGroup) (R : ℝ) (j : ℕ) :=
          expectedFactorialMeasure (ρ.map (fun Γ => primitiveConfigurationExact Γ R)) j
        (∀ p, IsProbabilityMeasure (eta p) ∧
          (∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
            (∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0) →
            Tendsto gs atTop atTop → Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 p.val) →
            ∀ R, Tendsto (fun m => totalVariationDistance
              ((surfaceRootedWPLaw SB (gs m) (ns m) (hs m)).map (fun Γ => primitiveConfigurationExact Γ R))
              ((eta p).map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0)) ∧
          (∀ R, α (eta p) R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
          ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
            (∫ a, extendWindowTest f.val a ∂α (eta p) R j) = fullPrintedLimitFunctional F p.val R hR j hj f) ∧
        (∀ R, α theta R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
        (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂α theta R j) = SphereFamily.criticalTotalFunctional F R hR j hj f) ∧
        (∀ (R : ℝ) (j : ℕ), Tendsto (fun p => totalVariationDistance (α (eta p) R j) (α theta R j))
          ParameterLaw.infinityParameterFilter (𝓝 0)) ∧
        ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j),
          Tendsto (fun p : ParameterLaw.PositiveDensity => sSup {b : ℝ | ∃ f : BorelWindowTest R j,
            (∀ a, |f.val a| ≤ 1) ∧ b = |fullPrintedLimitFunctional F p.val R hR j hj f-
              SphereFamily.criticalTotalFunctional F R hR j hj f|})
            ParameterLaw.infinityParameterFilter (𝓝 0) := by
  obtain ⟨F,hRep,eta,hData,_hCont,_hPlane,theta,hTheta,_hMTP,hCritical,hZero,hPrim,_hFull,_hBall⟩ :=
    exists_actual_all_bounded_critical_factorial_family A T AC SB W0 MI Slices C
  let : IsProbabilityMeasure theta := hTheta.1
  let (p : ParameterLaw.PositiveDensity) : IsProbabilityMeasure (eta p) := (hData p).1
  let α (ρ : Measure SurfaceGroup) (R : ℝ) (j : ℕ) :=
    expectedFactorialMeasure (ρ.map (fun Γ => primitiveConfigurationExact Γ R)) j
  have hpPrinted (p : ParameterLaw.PositiveDensity) (R : ℝ) (hR : 0 ≤ R) (j : ℕ)
      (hj : 0 < j) (f : BorelWindowTest R j) :
      (∫ a, extendWindowTest f.val a ∂α (eta p) R j) = fullPrintedLimitFunctional F p.val R hR j hj f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hData p
    exact h R hR j hj f
  have htv (R : ℝ) (j : ℕ) := ParameterLaw.actual_factorial_tv_of_primitive_tv_real
    eta (fun p => inferInstance) theta R j (hPrim R)
  refine ⟨F,hRep,eta,theta,hTheta.1,?_,hZero,hCritical,htv,?_⟩
  · intro p
    obtain ⟨hprob,_,_,hSource,_,_,_,_,hZeroP,hPrint⟩ := hData p
    exact ⟨hprob,fun gs ns hs hp hg hd => (hSource gs ns hs hp hg hd).1,hZeroP,hPrint⟩
  · intro R hR j hj
    let δ (p : ParameterLaw.PositiveDensity) := totalVariationDistance (α (eta p) R j) (α theta R j)
    let E (p : ParameterLaw.PositiveDensity) (f : BorelWindowTest R j) :=
      |fullPrintedLimitFunctional F p.val R hR j hj f-SphereFamily.criticalTotalFunctional F R hR j hj f|
    let U (p : ParameterLaw.PositiveDensity) :=
      {b : ℝ | ∃ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) ∧ b = E p f}
    let zeroTest : BorelWindowTest R j := ⟨fun _ => 0,measurable_const,0,le_rfl,by simp⟩
    have hU (p : ParameterLaw.PositiveDensity) : E p zeroTest ∈ U p := ⟨zeroTest,by simp [zeroTest],rfl⟩
    have hb (p : ParameterLaw.PositiveDensity) (b : ℝ) (h : b ∈ U p) : b ≤ 2*δ p := by
      obtain ⟨f,hf,rfl⟩ := h
      let := actual_expected_factorial_finite (eta p) R j
      let := actual_expected_factorial_finite theta R j
      have hglobal (a : Fin j → PSL2) : |extendWindowTest f.val a| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val 1 zero_le_one
          (fun t => by simpa only [Real.norm_eq_abs] using hf t) a
      unfold E
      rw [← hpPrinted p R hR j hj f, ← hCritical R hR j hj f]
      simpa only [δ,mul_one] using abs_integral_sub_le_two_mul_tv (α (eta p) R j) (α theta R j)
        (extendWindowTest f.val) (measurable_extendWindowTest f.val f.property.1) 1 zero_le_one hglobal
    change Tendsto (fun p => sSup (U p)) _ _
    apply squeeze_zero (fun p => ?_) (fun p => csSup_le ⟨_,hU p⟩ (hb p))
      (by simpa only [mul_zero] using (htv R j).const_mul 2)
    exact (abs_nonneg _).trans (le_csSup ⟨2*δ p,hb p⟩ (hU p))

end WP.V5.Local.CriticalAllWindows
