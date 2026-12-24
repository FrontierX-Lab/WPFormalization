import Papers.WP.Proof.Local.ActualQuenchedSource.Quenched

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
/-- ONE actual IRS retains the complete joint FULL-window witness, primitive
windows and measured balls for ALL source sequences, as well as the SAME
annealed, unimodular and quenched unframed law. No converse from an arbitrary
unframed annealed terminal to framed/full-window convergence is assumed. -/
theorem exists_same_actual_full_window_annealed_quenched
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
      QuenchedAt SB C lam (unframedQuotientLaw C eta) := by
  obtain ⟨L, hL⟩ := FiniteDensityLaw.exists_common_actual_window_reference SB W0 Slices lam hlam
  obtain ⟨g, n, hs, hpos, hg, hd⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  obtain ⟨eta, heta, hInv, _hprim, hfull, _hball⟩ :=
    FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
      SB C g n hs hpos (FiniteDensityLaw.actual_factorial_cauchy_of_reference SB g n hs hpos L
        (hL T MI g n hs hg hd))
  let : IsProbabilityMeasure eta := heta
  have hIRS : IsSurfaceIRS eta := actual_surfaceIRS_of_reframe_invariant eta hInv
  have hAll (gs ns : ℕ → ℕ) (hstable : ∀ k, WP.Stable (gs k) (ns k))
      (hpositive : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
      (hgenus : Tendsto gs atTop atTop)
      (hdensity : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam)) :
      (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hstable k)).map
          (fun Gamma => primitiveConfigurationExact Gamma R))
        (eta.map (fun Gamma => primitiveConfigurationExact Gamma R))) atTop (𝓝 0)) ∧
      (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hstable k)).map
          (fun Gamma => actualFullWindow Gamma N))
        (eta.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        (wpBallLaw SB C (gs k) (ns k) (hstable k) r)
        (eta.map (fun Gamma => quotientBall C Gamma r))) atTop (𝓝 0) := by
    obtain ⟨theta, htheta, _hInvTheta, hprimTheta, hfullTheta, hballTheta⟩ :=
      FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
        SB C gs ns hstable hpositive
          (FiniteDensityLaw.actual_factorial_cauchy_of_reference SB gs ns hstable hpositive L
            (hL T MI gs ns hstable hgenus hdensity))
    let : IsProbabilityMeasure theta := htheta
    have heq : theta = eta := common_window_means_group_limits_unique
      (fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hstable k))
      (fun k => surfaceRootedWPLaw SB (g k) (n k) (hs k))
      (fun k => surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hstable k) (hpositive k))
      (fun k => surfaceRootedWPLaw_isProbability SB (g k) (n k) (hs k) (hpos k))
      theta eta hfullTheta hfull L
      (hL T MI gs ns hstable hgenus hdensity) (hL T MI g n hs hg hd)
    subst theta
    exact ⟨hprimTheta, hfullTheta, hballTheta⟩
  have hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C eta) := by
    refine ⟨unframedQuotientLaw_isProbability C eta, ?_⟩
    intro gs ns hstable hpositive hgenus hdensity r
    simpa only [unframedQuotientLaw_ballLaw] using
      (hAll gs ns hstable hpositive hgenus hdensity).2.2 r
  refine ⟨eta, heta, hInv, hIRS, hAll, hAnnealed,
    MarkedQuotientMTP.actual_surfaceIRS_unframed_unimodular C eta hIRS, ?_⟩
  intro gs ns hstable _hpositive hgenus hdensity r f hf hb
  exact ActualFullConcentration.actual_same_annealed_quenched A T AC SB W0 MI Slices C
    (unframedQuotientLaw C eta) gs ns hstable hgenus lam hlam hdensity hAnnealed r f hf hb

end WP.V5.Local.JointPlanarFamily
