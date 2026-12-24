import Papers.WP.Proof.Local.SphereFamilyEndpoint.ActualCyclicSphere
import Papers.WP.Proof.Local.SphereFamilyEndpoint.ActualNonannularSphere
import Papers.WP.Proof.Local.CriticalFactorialAllWindows.PrintedLimit
import Papers.WP.Proof.Local.RealWindowFactorialConcentration.Printed

/-! Finite-sphere arm of W.7 on the original WP factorial measures. The
limiting signed window test is the same critical one as for the parameter arm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.SphereFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof
open WP.V5.RawFibre WP.V5.FiniteMean WP.V5.AnnularMean WP.V5.Local.ParabolicMean
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CoherentLift WP.V5.Stage1.AnnularBound
open WP.V5.Stage1.SphereMean WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local.AnnularVariance

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (MI : MirzakhaniIntegration G H T)

include W0 S T AC MI in
/-- The signed finite-sphere source decomposition (W.6), before taking any
limit, with all three terms genuinely WP-integrable. -/
theorem spherical_prelimit_three_term (n : ℕ) (hs : WP.Stable 0 (n+1))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : BorelWindowTest R j) (hf : ∀ t, |f.val t| ≤ 1) :
    prelimitWindowIntegral SB 0 (n+1) hs R j f.val =
      ((((n+1:ℕ):ℝ)*parabolicWindowFibre R j f.val+
        (∫ X : G.Moduli 0 (n+1) (fun _ => 0),
          ∑' gamma : SimpleCurve (A.model 0 (n+1) X),
            hyperbolicSignedFibre ((A.model 0 (n+1) X).curves.length gamma.val)
              ((A.model 0 (n+1) X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val)
            ∂wpProbability G 0 (n+1)))/(2*Real.pi*((n:ℝ)-1)))+
      (∫ X, WP.V5.OuterSigned.sourceSigned (A.model 0 (n+1) X) (hc 0 (n+1) X)
        (SB.regularity 0 (n+1) hs X) R j (extendWindowTest f.val) ∂wpProbability G 0 (n+1)) /
          (2*Real.pi*((n:ℝ)-1)) := by
  let μ := wpProbability G 0 (n+1)
  let pc := (((n+1:ℕ):ℝ)*parabolicWindowFibre R j f.val)
  let sa (X : G.Moduli 0 (n+1) (fun _ => 0)) :=
    ∑' gamma : SimpleCurve (A.model 0 (n+1) X),
      hyperbolicSignedFibre ((A.model 0 (n+1) X).curves.length gamma.val)
        ((A.model 0 (n+1) X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val)
  let sn (X : G.Moduli 0 (n+1) (fun _ => 0)) :=
    WP.V5.OuterSigned.sourceSigned (A.model 0 (n+1) X) (hc 0 (n+1) X)
      (SB.regularity 0 (n+1) hs X) R j (extendWindowTest f.val)
  let _ := source_wp_probability (G := G) 0 (n+1) hs
  obtain ⟨K,_hK,hMeas,hBound⟩ := actual_annular_weight_bounded R j hj f.val f.property.1 1 hf
  have hIa : Integrable sa μ := by
    have hI := (original_simple_signed_mean T MI hs R _ hMeas K (fun t _ => hBound t)).1
    exact hI.congr (Eventually.of_forall (fun X =>
      (source_annular_sum_eq_old A T AC X R j hj f.val).symm))
  have hIp : Integrable (fun _ : G.Moduli 0 (n+1) (fun _ => 0) => pc) μ := integrable_const _
  let beta := sourceCuspEquiv W0 0 (n+1) hs
  have hLabels : SourceLabelsAgree A hc beta W0 hs := sourceCuspEquiv_labels W0 0 (n+1) hs
  have h11 : (0,n+1) ≠ (1,1) := by
    intro h
    have hz := congrArg Prod.fst h
    omega
  have h20 : (0,n+1) ≠ (2,0) := by
    intro h
    have hz := congrArg Prod.fst h
    omega
  have hIn : Integrable sn μ := by
    have h := WP.V5.OuterSigned.integrable_sourceSigned (SB := SB) A hc hs T W0 S beta hLabels
      h11 h20 R hR j hj f.val f.property.1 1 zero_le_one hf
    exact h.smul_measure (ENNReal.inv_ne_top.mpr (actual_wp_mass_nonzero 0 (n+1) hs))
  have hInt := integral_add (hIp.add hIa) hIn
  have hInt' := integral_add hIp hIa
  simp only [Pi.add_apply] at hInt hInt'
  have he (X : G.Moduli 0 (n+1) (fun _ => 0)) :
      (∫ fr : FrameBundle (SB.group 0 (n+1) hs X),
        ∑ t : OrderedTuple (frameConfiguration (SB.group 0 (n+1) hs X) R fr).atoms j,
          f.val (orderedTupleInWindow (SB.group 0 (n+1) hs X) R fr j t)
        ∂frameMeasure (SB.group 0 (n+1) hs X)) = pc + sa X + sn X :=
    actual_three_term_frame_identity (A.model 0 (n+1) X) (hc 0 (n+1) X) (SB.regularity 0 (n+1) hs X)
      (chosenSourceLift (A.model 0 (n+1) X).surface) ((W0.typeData 0 (n+1) hs).sourceCusps X).peripheral
      R hR j hj f.val f.property.1 1 hf
  rw [source_prelimit_window_identity SB W0 0 (n+1) hs R hR (actual_wp_mass_nonzero 0 (n+1) hs) j f.val f.property.1
    ⟨1,fun t => by simpa only [Real.norm_eq_abs] using hf t⟩,
    integral_congr_ae (Eventually.of_forall he),hInt,hInt',integral_const]
  have hn : (2:ℝ)*((0:ℕ):ℝ)-2+((n+1:ℕ):ℝ) = (n:ℝ)-1 := by push_cast; ring
  rw [hn]
  change (2*Real.pi*((n:ℝ)-1))⁻¹ *
      (μ.real univ • pc + (∫ X, sa X ∂μ) + ∫ X, sn X ∂μ) =
        (pc+(∫ X, sa X ∂μ))/(2*Real.pi*((n:ℝ)-1))+
          (∫ X, sn X ∂μ)/(2*Real.pi*((n:ℝ)-1))
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,div_eq_mul_inv]
  ring

variable (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF T AC MI in
/-- The uniform second limit of Proposition W.7 on the actual finite sphere
prelimit and the same original critical W.4 functional. -/
theorem actual_sphere_prelimit_factorial_uniform_w7 (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hs : WP.Stable 0 (n+1),
      ∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) →
      |prelimitWindowIntegral SB 0 (n+1) hs R j f.val - criticalTotalFunctional F R hR j hj f| ≤ ε := by
  intro ε he
  have hd : 0 < ε/2 := by positivity
  filter_upwards [actual_sphere_cyclic_uniform_w7 A T AC MI R hR (ε/2) hd,
    actual_sphere_source_nonannular_uniform_w7 W0 S F hF T R hR j hj (ε/2) hd] with n hCyc hNon
  intro hs f hf
  rw [spherical_prelimit_three_term W0 S T AC MI n hs R hR j hj f hf]
  unfold criticalTotalFunctional
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [hCyc j hj f hf,hNon hs f hf])

end WP.V5.Local.SphereFamily

namespace WP.V5.Local.CriticalAllWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.HyperbolicLaw WP.V5.Local.Statements WP.V5.Local.DoubleSurface
open WP.V5.Local.AreaRootedBalls WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.RawFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)

include MI in
/-- Proposition W.7 on the original measures, with a common critical
measure for the parameter and finite-sphere limits. At positive orders both
suprema are over all original unit Borel tests. Order zero is identical
for the parameter, critical and finite-sphere laws. -/
theorem exists_actual_genus_zero_factorial_limits_w7 (C : QuotientClassicalGeometry) :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho)) =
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
        ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂α (eta p) R j) = WP.V5.RootLength.fullPrintedLimitFunctional F p.val R hR j hj f) ∧
      (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
        (∫ a, extendWindowTest f.val a ∂α theta R j) = SphereFamily.criticalTotalFunctional F R hR j hj f) ∧
      (∀ R, (∀ p, α (eta p) R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
        α theta R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      (∀ n (hs : WP.Stable 0 (n+1)) R,
        prelimitFactorialMeasure SB 0 (n+1) hs R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      (∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j),
        Tendsto (fun p : ParameterLaw.PositiveDensity => sSup {b : ℝ | ∃ f : BorelWindowTest R j,
          (∀ a, |f.val a| ≤ 1) ∧ b = |(∫ a, extendWindowTest f.val a ∂α (eta p) R j) -
            (∫ a, extendWindowTest f.val a ∂α theta R j)|}) ParameterLaw.infinityParameterFilter (𝓝 0)) ∧
      ∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j) (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ hs : WP.Stable 0 (n+1),
          sSup {b : ℝ | ∃ f : BorelWindowTest R j,
            (∀ a, |f.val a| ≤ 1) ∧ b = |(∫ a, extendWindowTest f.val a ∂prelimitFactorialMeasure SB 0 (n+1) hs R j) -
              (∫ a, extendWindowTest f.val a ∂α theta R j)|} ≤ ε := by
  obtain ⟨F,hRep,eta,theta,hTheta,hData,hZero,hCritical,_hParamTV,hParam⟩ :=
    exists_actual_printed_parameter_factorial_limit_w7 A T AC SB W0 MI S C
  refine ⟨F,hRep,eta,theta,hTheta,fun p => ⟨(hData p).1,(hData p).2.1,(hData p).2.2.2⟩,hCritical,
    fun R => ⟨fun p => (hData p).2.2.1 R,hZero R⟩,?_,?_,?_⟩
  · intro n hs R
    exact WP.V5.Local.TupleIntegral.ZeroOrder.source_prelimit_factorial_zero SB 0 (n+1) hs R
      (WP.V5.FiniteMean.actual_wp_mass_nonzero 0 (n+1) hs)
  · intro R hR j hj
    simpa only [(hData _).2.2.2 R hR j hj,hCritical R hR j hj] using hParam R hR j hj
  · intro R hR j hj ε he
    filter_upwards [SphereFamily.actual_sphere_prelimit_factorial_uniform_w7 W0 S T AC MI F hRep R hR j hj ε he] with n hn
    intro hs
    let zeroTest : BorelWindowTest R j := ⟨fun _ => 0,measurable_const,0,le_rfl,by simp⟩
    apply csSup_le
    · exact ⟨_,zeroTest,by simp [zeroTest],rfl⟩
    · rintro b ⟨f,hf,rfl⟩
      rw [hCritical R hR j hj f]
      exact hn hs f hf

end WP.V5.Local.CriticalAllWindows
