import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalLimitAnchoredIsoperimetry

/-! The literal (X.7) bound for all normalized Green fields at all
physical points of the original positive-density WP limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.BadCapMultiplicity

/-- On the same original WP limit as (20.1) and (20.2), at each physical
basepoint the threshold in (X.6) controls the original Green superlevel
area for every connected precompact Dirichlet domain. The bound is
uniform in both the domain and the choice of its normalized Green field. -/
theorem exists_original_wp_irs_with_x7_green_area_bound
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0) (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hDomains : ∀ (Γ : SurfaceGroup) (x : ℍ), area Γ univ = ⊤ →
      NativeSmoothDomainExhaustion Γ (lifts Γ) x)
    (hKernels : ∀ (Γ : SurfaceGroup) (x : ℍ), NativeFiniteDirichletGreenSource Γ (lifts Γ) x)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
        ∀ᵐ Γ ∂η, ∀ x : ℍ,
          let l := lifts Γ
          let _ := CoherentLift.lift_discrete (Deck Γ) l
          let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let _ := CoherentLift.lift_free (Deck Γ) l
          let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
          let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
          let κ := anchoredIsoperimetricCoefficient h
          ∃ V : ℝ, 1 ≤ V ∧
            ∀ U : Set Q, IsOpen U → IsConnected U → IsCompact (closure U) → π x ∈ U →
              ∀ u : Q → ℝ, ContinuousOn u (closure U \ {π x}) →
              (∀ p ∈ frontier U, u p = 0) →
              (∃ B : ℝ, ∀ᶠ p in 𝓝[≠] (π x), |u p - actualGreenLogPole l.group (π x) p| ≤ B) →
              ∀ hHarm : ∀ z : ℍ, π z ∈ U \ {π x} →
                HarmonicAt (realComplexLift l.group u) (z : ℂ),
              HasGreenUnitSource l.group U (π x) u hHarm →
              ∀ t : ℝ, 0 < t → greenSuperlevelArea l.group U (π x) u t ≤ max V (κ^2*t)⁻¹ := by
  obtain ⟨η,hP,hIRS,hA,hQ,hIso⟩ :=
    exists_original_wp_irs_with_x6_anchored_isoperimetry A T AC SB W0 MI S
      hTopology lifts hDomains hKernels lam hlam
  refine ⟨η,hP,hIRS,hA,hQ,?_⟩
  intro h hh hUpper
  filter_upwards [hIso h hh hUpper] with Γ hΓ
  intro x l _ _ _ Q π κ
  obtain ⟨V,hV,hBound⟩ := hΓ x
  have hκ : 0 < κ := by unfold κ anchoredIsoperimetricCoefficient; positivity
  refine ⟨V,hV,?_⟩
  intro U hOpen hConnected hComp hx u hCont hBoundary hNorm hHarm hUnit t ht
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConnected.isPreconnected
  have hPole := actual_green_field_tendsto_of_normalized_pole l.group (π x) u hNorm
  exact actual_green_superlevel_bound_of_unit_source l.group U hOpen hComp (π x) hx u hCont
    hBoundary hPole hHarm hUnit V κ (zero_lt_one.trans_le hV) hκ hBound t ht

end WP.V5.Local.ConformalWitness.AnchoredHull
