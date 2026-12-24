import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.BallTV
import Papers.WP.Proof.Local.CriticalFactorialAllWindows.Complete
import Papers.WP.Proof.Local.ParameterWindowLaw.TV
import Papers.WP.Proof.Local.ActualJointPlanarFamily.CuspOccupation
import Papers.WP.Proof.Local.BallBorel.UnframedCuspEvent

/-! The named area-rooted infinite sphere in (20.3) is the limit of the
same finite WP spheres as in Proposition W.7. Compare the exact ball laws. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CriticalAllWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.SurfaceRooting
open WP.V5.Local.WindowGroup WP.V5.Local.HyperbolicLaw WP.V5.Local.Statements
open WP.V5.Local.DoubleSurface WP.V5.Local.AreaRootedBalls WP.V5.Local.PrimitiveRecovery
open WP.V5.Local.FactorialGroup WP.V5.Local.SpatialInversion WP.V5.Local.InvariantLaw
open WP.V5.RawFibre WP.V5.MeasuredGeometry
open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.FiniteWPAreaLaw WP.V5.Brownian.BC.InfiniteAreaClassLaw
open WP.V5.Brownian.BC.QInfiniteRealization WP.V5.Brownian.BC.WPQStarClassCoupling
open WP.Probability.SpineClassicalProposal

private theorem tv_limit_unique {X : Type*} [MeasurableSpace X]
    (mu : ℕ → Measure X) (hmu : ∀ k, IsFiniteMeasure (mu k)) (nu eta : Measure X)
    [IsFiniteMeasure nu] [IsFiniteMeasure eta]
    (h1 : Tendsto (fun k => totalVariationDistance (mu k) nu) atTop (𝓝 0))
    (h2 : Tendsto (fun k => totalVariationDistance (mu k) eta) atTop (𝓝 0)) : nu = eta := by
  let (k : ℕ) : IsFiniteMeasure (mu k) := hmu k
  ext U hU
  have hEval (target : Measure X) [IsFiniteMeasure target]
      (h : Tendsto (fun k => totalVariationDistance (mu k) target) atTop (𝓝 0)) :
      Tendsto (fun k => (mu k U).toReal) atTop (𝓝 (target U).toReal) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp h ε he] with k hk
    rw [Real.dist_eq]
    exact (event_le_totalVariationDistance (mu k) target U hU).trans_lt
      ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hk))
  have h := tendsto_nhds_unique (hEval nu h1) (hEval eta h2)
  rw [←ENNReal.ofReal_toReal (measure_ne_top nu U),←ENNReal.ofReal_toReal (measure_ne_top eta U),h]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W0)

include MI in
private theorem finite_sphere_to_printed_critical (C : QuotientClassicalGeometry)
    (F : FibreFamily G)
    (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f ((Slices.typeSource g n st).toOriginal L hL (toModuli rho)) =
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val))
    (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta]
    (hCritical : ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
      (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
        (theta.map (fun Γ => primitiveConfigurationExact Γ R)) j) =
        SphereFamily.criticalTotalFunctional F R hR j hj f)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2)) (r : ℝ≥0) :
    Tendsto (fun k => totalVariationDistance (wpBallLaw SB C 0 ((k+1)+2) (hs k) r)
      (ballLaw C (unframedQuotientLaw C theta) r)) atTop (𝓝 0) := by
  let rho (k : ℕ) := surfaceRootedWPLaw SB 0 ((k+1)+2) (hs k)
  have hP (k : ℕ) : IsProbabilityMeasure (rho k) :=
    surfaceRootedWPLaw_isProbability SB 0 ((k+1)+2) (hs k)
      (WP.V5.FiniteMean.actual_wp_mass_nonzero 0 ((k+1)+2) (hs k))
  have hQ (N : ℕ) := ParameterLaw.actual_primitive_tv_of_factorial_tv rho hP theta N
    (fun j hj => by
      let hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
      apply ParameterLaw.actual_factorial_tv_of_uniform_reference rho hP theta N j
        (fun k f => prelimitWindowIntegral SB 0 ((k+1)+2) (hs k) N j f.val)
        (SphereFamily.criticalTotalFunctional F N hN j hj)
      · intro k f _
        dsimp [rho]
        rw [source_expected_factorial_eq_prelimit]
        rfl
      · intro f _
        exact hCritical N hN j hj f
      · intro ε he
        exact ((tendsto_add_atTop_nat 2).eventually (SphereFamily.actual_sphere_prelimit_factorial_uniform_w7
          W0 Slices T AC MI F hF N hN j hj ε he)).mono (fun k hk => hk (hs k)))
  simpa only [rho,wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] using
    ParameterLaw.actual_ball_tv_of_primitive_tv C rho hP theta hQ r

private theorem same_actual_wp_sphere_ball_limit (C : QuotientClassicalGeometry)
    (theta : Measure SurfaceGroup) [IsProbabilityMeasure theta]
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2)) (r : ℝ≥0)
    (native : Measure CompactGHP) [IsProbabilityMeasure native]
    (hTheta : Tendsto (fun k => totalVariationDistance (wpBallLaw SB C 0 ((k+1)+2) (hs k) r)
      (ballLaw C (unframedQuotientLaw C theta) r)) atTop (𝓝 0))
    (hNative : Tendsto (fun k => totalVariationDistance (wpBallLaw SB C 0 ((k+1)+2) (hs k) r)
      native) atTop (𝓝 0)) :
    ballLaw C (unframedQuotientLaw C theta) r = native := by
  let beta := ballLaw C (unframedQuotientLaw C theta) r
  let _ : IsProbabilityMeasure beta := by
    rw [show beta = (theta.map (fun g => quotientBall C g r)) from unframedQuotientLaw_ballLaw C theta r]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_quotientBall C r).aemeasurable).mpr inferInstance
  exact tv_limit_unique (fun k => wpBallLaw SB C 0 ((k+1)+2) (hs k) r)
    (fun k => by
      let _ := wpBallLaw_isProbability SB C 0 ((k+1)+2) (hs k) r
        (WP.V5.FiniteMean.actual_wp_mass_nonzero 0 ((k+1)+2) (hs k))
      infer_instance) beta native hTheta hNative

include MI Slices in
/-- Both endpoints of (20.3) use one actual finite-density WP family. The
critical IRS has the exact ball law of the native area-rooted Budd–Curien
infinite sphere, by the common finite-sphere TV limit. Normal BC dictionary
and Brownian representation inputs have the same scope as the native
coupling theorem. No target law or limit is an extra premise. -/
theorem exists_actual_local_endpoints_native_sphere :
    ∃ σ : ℝ, 0<σ ∧ ∀ C : QuotientClassicalGeometry,
      ∃ (eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup) (theta : Measure SurfaceGroup),
        IsSurfaceIRS theta ∧
        (∀ p, IsSurfaceIRS (eta p) ∧ AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
          IsUnimodularHyperbolicLaw C (unframedQuotientLaw C (eta p)) ∧ QuenchedAt SB C p.val (unframedQuotientLaw C (eta p))) ∧
        (∀ p0 r, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r) (ballLaw C (unframedQuotientLaw C (eta p0)) r))
          (𝓝 p0) (𝓝 0)) ∧
        (∀ r : ℝ≥0, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r)
          (Measure.dirac (compactBallGHP ParameterLaw.actualH2Pointed r))) ParameterLaw.planeParameterFilter (𝓝 0)) ∧
        ∀ (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
          (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
          (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary SB (k+1) (hs k) (W0.typeData 0 ((k+1)+2) (hs k)) F)
          (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
            (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
            IsProbabilityMeasure (infiniteClassLaw R S) ∧
            ∀ r : ℝ≥0, let native := (infiniteClassLaw R S).map (fun x => measuredBall x r)
              ballLaw C (unframedQuotientLaw C theta) r = native ∧
              Tendsto (fun p => totalVariationDistance (ballLaw C (unframedQuotientLaw C (eta p)) r) native)
                ParameterLaw.infinityParameterFilter (𝓝 0) := by
  obtain ⟨σ,hσ,hNative⟩ := actual_wp_native_qstar_ball_tv SB
  refine ⟨σ,hσ,?_⟩
  intro C
  obtain ⟨F,hF,eta,hData,hCont,hPlane,theta,hTheta,hMTP,hCrit,hZero,hPrim,hFull,hBall⟩ :=
    exists_actual_all_bounded_critical_factorial_family A T AC SB W0 MI Slices C
  let _ : IsProbabilityMeasure theta := hTheta.1
  refine ⟨eta,theta,hTheta,?_,hCont,hPlane,?_⟩
  · intro p
    obtain ⟨_,_,hp,_hSource,ha,hu,hq,_⟩ := hData p
    exact ⟨hp,ha,hu,hq⟩
  · intro FBC R S hs D ΩB _ νB _ BB hB Z hZ hr
    obtain ⟨hInf,hBC⟩ := hNative C FBC R S hs (fun k => W0.typeData 0 ((k+1)+2) (hs k)) D
      ΩB νB BB hB Z hZ hr
    let _ : IsProbabilityMeasure (infiniteClassLaw R S) := hInf
    refine ⟨hInf,?_⟩
    intro r
    let native := (infiniteClassLaw R S).map (fun x => measuredBall x r)
    let _ : IsProbabilityMeasure native :=
      (Measure.isProbabilityMeasure_map_iff (measurable_properClosedBall r).aemeasurable).mpr inferInstance
    have hb := finite_sphere_to_printed_critical A T AC SB W0 MI Slices C F hF theta hCrit hs r
    have he := same_actual_wp_sphere_ball_limit A T AC SB C theta hs r native hb (hBC r)
    exact ⟨he, by simpa only [he] using hBall r⟩

open WP.V5.Local.JointPlanarFamily WP.V5.Local.BallBorel

include MI Slices in
/-- Theorem 20.1 on one actual WP family. The same unframed law is the
unique annealed limit, has the spatial L² limit and the original unimodular
transport, and gives both physical endpoints. Its actual unframed Borel cusp-root
event has the exact occupation probability (20.5). -/
theorem exists_unique_actual_wp_local_family :
    ∃ σ : ℝ, 0<σ ∧ ∀ C : QuotientClassicalGeometry,
      ∃ (eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup) (theta : Measure SurfaceGroup),
        IsSurfaceIRS theta ∧
        (∀ p, IsSurfaceIRS (eta p) ∧ AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
          IsUnimodularHyperbolicLaw C (unframedQuotientLaw C (eta p)) ∧ QuenchedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
          (∀ L : Measure (HyperbolicClass C), AnnealedAt SB C p.val L → L = unframedQuotientLaw C (eta p)) ∧
          ∀ b : ℝ, 0<b → b≤2 →
            (unframedQuotientLaw C (eta p)
              (shortParabolicClassEvent C (2*Real.arsinh (b/2)))).toReal =
              b*p.val/(2*Real.pi*(2+p.val))) ∧
        (∀ p0 r, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r) (ballLaw C (unframedQuotientLaw C (eta p0)) r))
          (𝓝 p0) (𝓝 0)) ∧
        (∀ r : ℝ≥0, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r)
          (Measure.dirac (compactBallGHP ParameterLaw.actualH2Pointed r))) ParameterLaw.planeParameterFilter (𝓝 0)) ∧
        ∀ (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
          (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
          (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary SB (k+1) (hs k) (W0.typeData 0 ((k+1)+2) (hs k)) F)
          (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
          (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
          ∀ Z : ΩB → Path, AEMeasurable Z νB →
            (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
            IsProbabilityMeasure (infiniteClassLaw R S) ∧
            ∀ r : ℝ≥0, let native := (infiniteClassLaw R S).map (fun x => measuredBall x r)
              ballLaw C (unframedQuotientLaw C theta) r = native ∧
              Tendsto (fun p => totalVariationDistance (ballLaw C (unframedQuotientLaw C (eta p)) r) native)
                ParameterLaw.infinityParameterFilter (𝓝 0) := by
  obtain ⟨σ,hσ,hNative⟩ := actual_wp_native_qstar_ball_tv SB
  refine ⟨σ,hσ,?_⟩
  intro C
  obtain ⟨F,hF,eta,hData,hCont,hPlane,theta,hTheta,hMTP,hCrit,hZero,hPrim,hFull,hBall⟩ :=
    exists_actual_all_bounded_critical_factorial_family A T AC SB W0 MI Slices C
  let _ : IsProbabilityMeasure theta := hTheta.1
  refine ⟨eta,theta,hTheta,?_,hCont,hPlane,?_⟩
  · intro p
    obtain ⟨hP,_,hp,hSource,ha,hu,hq,_⟩ := hData p
    let _ : IsProbabilityMeasure (eta p) := hP
    refine ⟨hp,ha,hu,hq,?_,?_⟩
    · intro L hL
      exact annealedAt_at_most_one SB C p.val p.property.le L (unframedQuotientLaw C (eta p)) hL ha
    · intro b hb hb2
      rw [unframedQuotientLaw_shortParabolicClassEvent]
      obtain ⟨gs,ns,hs,hpos,hg,hd⟩ := exists_positive_wp_density_sequence P G p.val p.property.le
      exact cusp_occupation_of_source_full_window_tv W0 gs ns hs hpos p.val p.property.le hg hd (eta p)
        (hSource gs ns hs hpos hg hd).2.1 b hb hb2
  · intro FBC R S hs D ΩB _ νB _ BB hB Z hZ hr
    obtain ⟨hInf,hBC⟩ := hNative C FBC R S hs (fun k => W0.typeData 0 ((k+1)+2) (hs k)) D
      ΩB νB BB hB Z hZ hr
    let _ : IsProbabilityMeasure (infiniteClassLaw R S) := hInf
    refine ⟨hInf,?_⟩
    intro r
    let native := (infiniteClassLaw R S).map (fun x => measuredBall x r)
    let _ : IsProbabilityMeasure native :=
      (Measure.isProbabilityMeasure_map_iff (measurable_properClosedBall r).aemeasurable).mpr inferInstance
    have hb := finite_sphere_to_printed_critical A T AC SB W0 MI Slices C F hF theta hCrit hs r
    have he := same_actual_wp_sphere_ball_limit A T AC SB C theta hs r native hb (hBC r)
    exact ⟨he, by simpa only [he] using hBall r⟩

end WP.V5.Local.CriticalAllWindows
