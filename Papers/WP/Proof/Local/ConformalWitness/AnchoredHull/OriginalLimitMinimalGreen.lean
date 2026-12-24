import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalLimitAnchoredIsoperimetry
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality

/-! The normalized minimal Green kernel after (X.7), on the original
positive-density limiting WP surface at every physical pole. -/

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
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.BadCapMultiplicity

/-- The original annealed and quenched positive-density WP limit has a
finite positive normalized minimal Green kernel at every pole, almost surely.
The kernel carries unit source, the logarithmic pole, and the original
comparison with every nonnegative normalized harmonic competitor. -/
theorem exists_original_wp_irs_with_normalized_minimal_green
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
      ∀ᵐ Γ ∂η, ∀ x : ℍ,
        let l := lifts Γ
        let _ := CoherentLift.lift_discrete (Deck Γ) l
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_free (Deck Γ) l
        let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
        let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
        ∃ L : Q → ℝ, (∀ q ≠ π x, 0 < L q) ∧
          (∃ hH : ∀ z : ℍ, π z ≠ π x → HarmonicAt (realComplexLift l.group L) (z : ℂ),
            HasGreenUnitSource l.group univ (π x) L (fun z hz => hH z hz.2)) ∧
          (∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x), |L q - actualGreenLogPole l.group (π x) q| ≤ B) ∧
          ∀ v : Q → ℝ, (∀ q ≠ π x, 0 ≤ v q) →
            (∀ z : ℍ, π z ≠ π x → HarmonicAt (realComplexLift l.group v) (z : ℂ)) →
            (∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x), |v q - actualGreenLogPole l.group (π x) q| ≤ B) →
            ∀ q ≠ π x, L q ≤ v q := by
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hArea,hIso⟩ :=
    exists_original_wp_irs_with_x6_anchored_isoperimetry_and_infinite_area A T AC SB W0 MI S
      hTopology lifts hDomains hKernels lam hlam
  refine ⟨η,hProb,hIRS,hAnnealed,hQuenched,?_⟩
  let h := capSubcriticalExponent lam / (4 * Real.pi)
  have hh : 0 < h := positive_cap_level lam hlam
  have hκ : 0 < anchoredIsoperimetricCoefficient h := by
    unfold anchoredIsoperimetricCoefficient
    positivity
  filter_upwards [hArea,hIso h hh le_rfl] with Γ hΓ hΓIso
  intro x l _ _ _ Q π
  obtain ⟨U,hU,hNest,hCover⟩ := hDomains Γ x hΓ
  have hChoice (n : ℕ) := hKernels Γ x (U n) (hU n).1 (hU n).2.1 (hU n).2.2.1
    (hU n).2.2.2.1 (hU n).2.2.2.2.1 (hU n).2.2.2.2.2
  choose u hValue hExt hCont hBoundary hUnit hNorm using hChoice
  choose hHarm hSource using hUnit
  have hUMono := monotone_nat_of_le_succ (fun n => subset_closure.trans (hNest n))
  obtain ⟨_,hPos,hMono⟩ := actual_normalized_dirichlet_green_family_monotone l.group (π x)
    U (fun n => (hU n).1) (fun n => (hU n).2.1) (fun n => (hU n).2.2.1)
    (fun n => (hU n).2.2.2.1) hNest u hValue hExt hCont hBoundary hHarm hNorm
  obtain ⟨V,hV,hBound⟩ := hΓIso x
  obtain ⟨hLimit,hH,hLog,hMin⟩ := actual_normalized_minimal_green_of_anchored_bound l.group
    ((actual_lift_total_area Γ l).trans hΓ) (π x) U (fun n => (hU n).1)
    (fun n => (hU n).2.1) (fun n => (hU n).2.2.1) (fun n => (hU n).2.2.2.1) hUMono
    hCover u hMono hExt hCont hBoundary hHarm hSource hPos hNorm
    V (anchoredIsoperimetricCoefficient h) (zero_lt_one.trans_le hV) hκ hBound
  exact ⟨fun q => ⨆ n, u n q,fun q hq => (hLimit q hq).2,hH,hLog,hMin⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
