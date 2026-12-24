import Papers.WP.Proof.Local.FiniteDensityLaw.Sequence
import Papers.WP.Proof.Local.HyperbolicLawReconstruction.Annealed
import Papers.WP.Proof.Local.InvariantLaw.QuotientLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup WP.V5.Local.Statements
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.Factorial.TVProof
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- ONE actual IRS and its unframed law work for every stable WP sequence with
this finite positive density. The common mean is constructed before all sequences;
there is no incoming Cauchy, limiting process, law or statistical-result field. -/
theorem exists_actual_irs_annealed (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0<lam) :
    ∃eta : Measure SurfaceGroup,IsSurfaceIRS eta ∧
      AnnealedAt SB C lam (unframedQuotientLaw C eta) := by
  obtain ⟨L,hL⟩:=exists_common_actual_window_reference SB W0 S lam hlam
  obtain ⟨g,n,hs,hpos,hg,hd⟩:=exists_positive_wp_density_sequence P G lam hlam.le
  obtain ⟨eta,heta,hInv,_,hfull,hball⟩:=
    FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
      SB C g n hs hpos (actual_factorial_cauchy_of_reference SB g n hs hpos L
        (hL T MI g n hs hg hd))
  let : IsProbabilityMeasure eta:=heta
  refine ⟨eta,actual_surfaceIRS_of_reframe_invariant eta hInv,
    unframedQuotientLaw_isProbability C eta,?_⟩
  intro gs ns hstable hpositive hgenus hdensity r
  obtain ⟨theta,htheta,_,hPrimTheta,hfullTheta,_⟩:=
    FrameRight.source_wp_invariant_group_primitive_and_ball_limit_of_factorial_cauchy
      SB C gs ns hstable hpositive
        (actual_factorial_cauchy_of_reference SB gs ns hstable hpositive L
          (hL T MI gs ns hstable hgenus hdensity))
  let : IsProbabilityMeasure theta:=htheta
  have heq : theta=eta:=common_window_means_group_limits_unique
    (fun k=>surfaceRootedWPLaw SB (gs k) (ns k) (hstable k))
    (fun k=>surfaceRootedWPLaw SB (g k) (n k) (hs k))
    (fun k=>surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hstable k) (hpositive k))
    (fun k=>surfaceRootedWPLaw_isProbability SB (g k) (n k) (hs k) (hpos k))
    theta eta hfullTheta hfull L
    (hL T MI gs ns hstable hgenus hdensity) (hL T MI g n hs hg hd)
  subst theta
  let : IsProbabilityMeasure (unframedQuotientLaw C eta) := unframedQuotientLaw_isProbability C eta
  let : IsFiniteMeasure (ballLaw C (unframedQuotientLaw C eta) r) := by
    unfold ballLaw
    infer_instance
  let (k : ℕ) : IsProbabilityMeasure (wpBallLaw SB C (gs k) (ns k) (hstable k) r) :=
    wpBallLaw_isProbability SB C (gs k) (ns k) (hstable k) r (hpositive k)
  exact squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => wp_ball_tv_le_primitive_window_tv SB C (gs k) (ns k) (hstable k) (hpositive k) eta r)
    (hPrimTheta (4*(r : ℝ)+1))

/-- The ORIGINAL finite-positive-density annealed local-TV target is proved,
including uniqueness among all original unframed candidate laws. Ordinary common
WP/core/quotient geometry remains explicit; no quenched variance is asserted. -/
theorem actual_localTVTarget (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) : LocalTVTarget SB C := by
  intro lam hlam
  apply existsUnique_annealed_of_exists SB C lam hlam.le
  obtain ⟨eta,_,h⟩:=exists_actual_irs_annealed SB W0 S T MI C lam hlam
  exact ⟨unframedQuotientLaw C eta,h⟩

end WP.V5.Local.FiniteDensityLaw
