import Papers.WP.Proof.Local.ActualJointPrintedFamily.Family
import Papers.WP.Proof.Local.ParameterWindowLaw.PlaneMetric
import Papers.WP.Proof.Local.CriticalModelLaw.Critical
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Mean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.JointPrintedFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion WP.V5.Local.DoubleSurface
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W0)

open WP.V5.RawFibre WP.V5.Local.BorderedWP WP.V5.RootLength
include W0 MI Slices in
/-- ONE coherent actual W.4 family with its original source and full-window
witnesses, finite-parameter ball-TV continuity, literal H2 endpoint, and the
actual critical IRS endpoint with SAME-F critical moments. -/
theorem exists_actual_joint_printed_family_with_parameter_endpoints
    (C : QuotientClassicalGeometry) :
    ∃ F : FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((Slices.typeSource g n st).toOriginal L hL (toModuli rho))=
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup
            (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
    ∃ eta : {lam : ℝ // 0<lam} → Measure SurfaceGroup,
    (∀ p : {lam : ℝ // 0<lam},
      IsProbabilityMeasure (eta p) ∧
      (∀ q : PSL2, (eta p).map (fun Gamma => reframedSurface Gamma q) = (eta p)) ∧
      IsSurfaceIRS (eta p) ∧
      (∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        (∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0) →
        Tendsto gs atTop atTop →
        Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 p.val) →
        (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
            (fun Gamma => primitiveConfigurationExact Gamma R))
          ((eta p).map (fun Gamma => primitiveConfigurationExact Gamma R))) atTop (𝓝 0)) ∧
        (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
            (fun Gamma => actualFullWindow Gamma N))
          ((eta p).map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) ∧
        ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw SB C (gs k) (ns k) (hs k) r)
          ((eta p).map (fun Gamma => quotientBall C Gamma r))) atTop (𝓝 0)) ∧
      AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C (eta p)) ∧
      QuenchedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
      (∀ᵐ Gamma ∂(eta p),
        (∀ (K : Set (OrbitSurface Gamma)), IsCompact K →
          ∀ (B : Set K) (p b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0) ∧
        area Gamma univ = ⊤) ∧
      (∀ R : ℝ, expectedFactorialMeasure
        ((eta p).map (fun Gamma => primitiveConfigurationExact Gamma R)) 0 =
        Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      ∀ (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j),
        (∫a, extendWindowTest f.val a ∂expectedFactorialMeasure
          ((eta p).map (fun Gamma => primitiveConfigurationExact Gamma R)) j) =
          fullPrintedLimitFunctional F p.val R hR j hj f) ∧
    (∀p0 : {lam : ℝ // 0<lam},∀r : ℝ≥0,Tendsto
      (fun p : {lam : ℝ // 0<lam} => totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C (eta p0)) r)) (𝓝 p0) (𝓝 0)) ∧
    (∀r : ℝ≥0,Tendsto (fun p : {lam : ℝ // 0<lam} => totalVariationDistance
      (ballLaw C (unframedQuotientLaw C (eta p)) r)
      (Measure.dirac (WP.V5.MeasuredGeometry.compactBallGHP ParameterLaw.actualH2Pointed r)))
      ParameterLaw.planeParameterFilter (𝓝 0)) ∧
    ∃theta : Measure SurfaceGroup,IsSurfaceIRS theta ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C theta) ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          SphereFamily.criticalTotalFunctional F (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      (∀R : ℝ,expectedFactorialMeasure
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) 0=
        Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      (∀R : ℝ,Tendsto (fun p : {lam : ℝ // 0<lam} => totalVariationDistance
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma R))
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma R)))
        ParameterLaw.infinityParameterFilter (𝓝 0)) ∧
      (∀N : ℕ,Tendsto (fun p : {lam : ℝ // 0<lam} => totalVariationDistance
        ((eta p).map (fun Gamma=>actualFullWindow Gamma N))
        (theta.map (fun Gamma=>actualFullWindow Gamma N)))
        ParameterLaw.infinityParameterFilter (𝓝 0)) ∧
      ∀r : ℝ≥0,Tendsto (fun p : {lam : ℝ // 0<lam} => totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C theta) r))
        ParameterLaw.infinityParameterFilter (𝓝 0) := by
  obtain ⟨F,hF,eta,hData⟩ :=
    exists_same_actual_joint_full_printed_factorial_family A T AC SB W0 MI Slices C
  have hIRS (p : ParameterLaw.PositiveDensity) : IsSurfaceIRS (eta p) := by
    obtain ⟨_,_,hi,_,_,_,_,_,_,_⟩ := hData p
    exact hi
  let (p : ParameterLaw.PositiveDensity) : IsProbabilityMeasure (eta p) := (hIRS p).1
  have hA (p : ParameterLaw.PositiveDensity) :
      AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) := by
    obtain ⟨_,_,_,_,ha,_,_,_,_,_⟩ := hData p
    exact ha
  have hPrinted (p : ParameterLaw.PositiveDensity) (R : ℝ) (hR : 0≤R)
      (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=
        fullPrintedLimitFunctional F p.val R hR j hj f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := hData p
    exact hp R hR j hj f
  have hMoment (p : ParameterLaw.PositiveDensity) (N j : ℕ) (hj : 0<j)
      (f : BorelWindowTest (N:ℝ) j) (_hf : ∀a,|f.val a|≤1) :
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
        WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj f := by
    rw [hPrinted p (N:ℝ) (Nat.cast_nonneg N) j hj f]
    exact (total_functional_eq_full_printed W0 Slices F hF p.val p.property
      (N:ℝ) (Nat.cast_nonneg N) j hj f).symm
  obtain ⟨theta,hTheta,hCritical,hPrimN,hBall⟩ := CriticalModelLaw.critical_group_of_uniform_factorials
    C eta hIRS
    (fun p N j hj => WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj)
    (fun N j hj => SphereFamily.criticalTotalFunctional F (N:ℝ) (Nat.cast_nonneg N) j hj)
    hMoment (fun N j hj eps heps =>
      (SphereFamily.actual_family_infinity_uniform W0 Slices F hF
        (N:ℝ) (Nat.cast_nonneg N) j hj eps heps).comap (fun p : ParameterLaw.PositiveDensity => p.val))
  let : IsProbabilityMeasure theta := hTheta.1
  have hCont := (ParameterLaw.original_annealed_family_continuous_plane
    SB W0 Slices T MI C (fun p => unframedQuotientLaw C (eta p)) hA).1
  have hPlane := ParameterLaw.original_annealed_family_plane_actualH2
    SB W0 Slices T MI C (fun p => unframedQuotientLaw C (eta p)) hA
  have hFull (N : ℕ) : Tendsto (fun p : ParameterLaw.PositiveDensity => totalVariationDistance
      ((eta p).map (fun Gamma => actualFullWindow Gamma N))
      (theta.map (fun Gamma => actualFullWindow Gamma N)))
      ParameterLaw.infinityParameterFilter (𝓝 0) :=
    squeeze_zero (fun _ => TVProof.totalVariationDistance_nonneg _ _)
      (fun p => WP.V5.Local.WindowProjective.full_window_tv_le_primitive_tv (eta p) theta N)
      (hPrimN N)
  have hPrim (R : ℝ) : Tendsto (fun p : ParameterLaw.PositiveDensity => totalVariationDistance
      ((eta p).map (fun Gamma => primitiveConfigurationExact Gamma R))
      (theta.map (fun Gamma => primitiveConfigurationExact Gamma R)))
      ParameterLaw.infinityParameterFilter (𝓝 0) := by
    obtain ⟨N,hN⟩ := exists_nat_ge R
    exact squeeze_zero (fun _ => TVProof.totalVariationDistance_nonneg _ _)
      (fun p => primitive_window_tv_le_full_window_tv (eta p) theta N R hN) (hFull N)
  exact ⟨F,hF,eta,hData,hCont,hPlane,theta,hTheta,
    MarkedQuotientMTP.actual_surfaceIRS_unframed_unimodular C theta hTheta,
    hCritical,fun R => actual_zero_factorial_measure theta R,hPrim,hFull,hBall⟩

end WP.V5.Local.JointPrintedFamily
