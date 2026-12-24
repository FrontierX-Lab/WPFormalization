import Papers.WP.Proof.Local.ActualJointPrintedFamily.Zero
import Papers.WP.Proof.Local.ActualJointPlanarFamily.Planar
import Papers.WP.Proof.Local.CriticalModelLaw.RealFactorial
import Papers.WP.Proof.Local.SourceMeanScaling.Mean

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
/-- W.4 for ONE actual source F and ONE actual eta family before ALL
parameters/windows/orders/bounded tests/source sequences. Original joint
FULL windows, j=0 unit mass and the positive-order FULL printed formula
remain simultaneous with quenched convergence and actual planarity/area. -/
theorem exists_same_actual_joint_full_printed_factorial_family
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
    ∀ p : {lam : ℝ // 0<lam},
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
          fullPrintedLimitFunctional F p.val R hR j hj f := by
  obtain ⟨F,hF,hMean⟩ := WP.V5.MeanScale.exists_actual_full_printed_mean_bounded_model.{v,w,z} W0 Slices
  have he (p : {lam : ℝ // 0<lam}) : ∃ eta : Measure SurfaceGroup,
      IsProbabilityMeasure eta ∧
      (∀ q : PSL2, eta.map (fun Gamma => reframedSurface Gamma q) = eta) ∧
      IsSurfaceIRS eta ∧
      (∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        (∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0) →
        Tendsto gs atTop atTop →
        Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 p.val) →
        (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
            (fun Gamma => primitiveConfigurationExact Gamma R))
          (eta.map (fun Gamma => primitiveConfigurationExact Gamma R))) atTop (𝓝 0)) ∧
        (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
            (fun Gamma => actualFullWindow Gamma N))
          (eta.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) ∧
        ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw SB C (gs k) (ns k) (hs k) r)
          (eta.map (fun Gamma => quotientBall C Gamma r))) atTop (𝓝 0)) ∧
      AnnealedAt SB C p.val (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) ∧
      QuenchedAt SB C p.val (unframedQuotientLaw C eta) ∧
      (∀ᵐ Gamma ∂eta,
        (∀ (K : Set (OrbitSurface Gamma)), IsCompact K →
          ∀ (B : Set K) (p b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0) ∧
        area Gamma univ = ⊤) ∧
      (∀ R : ℝ, expectedFactorialMeasure
        (eta.map (fun Gamma => primitiveConfigurationExact Gamma R)) 0 =
        Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      ∀ (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j),
        (∫a, extendWindowTest f.val a ∂expectedFactorialMeasure
          (eta.map (fun Gamma => primitiveConfigurationExact Gamma R)) j) =
          fullPrintedLimitFunctional F p.val R hR j hj f := by
    obtain ⟨eta,heta,hInv,hIRS,hAll,hAnnealed,hMTP,hQuenched,hGeo⟩ :=
      JointPlanarFamily.exists_same_actual_planar_infinite_annealed_quenched
        A T AC SB W0 MI Slices C p.val p.property
    let : IsProbabilityMeasure eta := heta
    refine ⟨eta,heta,hInv,hIRS,hAll,hAnnealed,hMTP,hQuenched,hGeo,
      fun R => actual_zero_factorial_measure eta R,?_⟩
    intro R hR j hj f
    obtain ⟨gs,ns,hs,hpos,hg,hd⟩ := exists_positive_wp_density_sequence P G p.val p.property.le
    have hlim : Tendsto (fun k => prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val)
        atTop (𝓝 (fullPrintedLimitFunctional F p.val R hR j hj f)) := by
      obtain ⟨K,hK,hf⟩ := f.property.2
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      obtain ⟨N,hN⟩ := hMean T MI gs ns hs hg p.val p.property hd R hR j hj K hK
        (eps/2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with k hk
      simpa only [Real.dist_eq] using (hN k hk f hf).trans_lt (by linarith : eps/2<eps)
    apply CriticalModelLaw.actual_real_factorial_reference_eq
      (fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hs k))
      (fun k => surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k))
      eta R hR j ((hAll gs ns hs hpos hg hd).1 R) f
    simpa only [source_expected_factorial_eq_prelimit,prelimitWindowIntegral] using hlim
  choose eta heta using he
  exact ⟨F,hF,eta,heta⟩

end WP.V5.Local.JointPrintedFamily
