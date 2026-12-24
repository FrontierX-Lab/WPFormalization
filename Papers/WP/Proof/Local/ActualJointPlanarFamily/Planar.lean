import Papers.WP.Proof.Local.ActualJointPlanarFamily.FullWindows
import Papers.WP.Proof.Local.ConformalWitness.CompactPairPlanarity.Planarity
import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.SourceAreaEscape
import Papers.WP.Proof.Local.PositiveGenusScreenRecord.Limit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.JointPlanarFamily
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

include W0 MI Slices in
/-- SAME actual eta with its original joint full-window witness, annealed
and quenched law, genuine compact-pair planarity and infinite actual area. -/
theorem exists_same_actual_planar_infinite_annealed_quenched
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0 < lam) :
    ∃ eta : Measure SurfaceGroup, IsProbabilityMeasure eta ∧
      (∀ q : PSL2, eta.map (fun Gamma => reframedSurface Gamma q) = eta) ∧
      IsSurfaceIRS eta ∧
      (∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        (∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0) →
        Tendsto gs atTop atTop →
        Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam) →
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
      AnnealedAt SB C lam (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) ∧
      QuenchedAt SB C lam (unframedQuotientLaw C eta) ∧
      (∀ᵐ Gamma ∂eta,
        (∀ (K : Set (OrbitSurface Gamma)), IsCompact K →
          ∀ (B : Set K) (p b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0) ∧
        area Gamma univ = ⊤) := by
  obtain ⟨eta, heta, hInv, hIRS, hAll, hAnnealed, hMTP, hQuenched⟩ :=
    exists_same_actual_full_window_annealed_quenched A T AC SB W0 MI Slices C lam hlam
  let : IsProbabilityMeasure eta := heta
  obtain ⟨gs, ns, hs, hpos, hg, hd⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  let nu := fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (nu k) :=
    surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k)
  have hfull := (hAll gs ns hs hpos hg hd).2.1
  have hzero (N : ℕ) : Tendsto (fun k =>
      ((nu k) {Gamma | ConformalWitness.BasedLoops.alternatingPair Gamma N}).toReal)
      atTop (𝓝 0) :=
    ScreenRecord.actual_source_alternating_screen_probability_tendsto_zero
      SB W0 Slices T MI gs ns hs hg lam hlam hd N
  have hPlan := ConformalWitness.CompactPairPlanarity.ae_all_compact_pairs_genus_zero_of_window_tv
    eta nu hInv hfull hzero
  have hArea := ConformalWitness.CovolumeWindows.actual_source_limit_ae_infinite_area
    SB gs ns hs hpos hg eta hfull
  refine ⟨eta, heta, hInv, hIRS, hAll, hAnnealed, hMTP, hQuenched, ?_⟩
  filter_upwards [hPlan, hArea] with Gamma hp ha
  exact ⟨hp, ha⟩

end WP.V5.Local.JointPlanarFamily
