import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeFiniteDensityConformal
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryAnchoredBound

/-! The original (X.6) at every physical basepoint of the positive-density
WP limit, with its native finite waist sides and anchored bad-cap bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Topology.StandardOrientable

private theorem actual_nonnelementary_x6_of_native_green_sources
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ) :
    let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ := CoherentLift.lift_discrete (Deck Γ) l
    let _ := CoherentLift.lift_free (Deck Γ) l
    let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    let A := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
    ∀ h : ℝ, 0 < h → ¬ IsCyclic (Deck Γ) →
      (∀ Y : Set Q, A Y ≠ 0 → sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤) →
      area Γ univ = ⊤ → HasFiniteWaistSide l.group →
      NativeSmoothDomainExhaustion Γ l x → NativeFiniteDirichletGreenSource Γ l x →
      ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set Q, IsOpen D → IsConnected D →
        IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
        V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤
          (Measure.hausdorffMeasure 1 (frontier D)).toReal := by
  intro _ _ _ Q π A h hh hNoncyclic hBad hArea hSides hDomains hKernels
  obtain ⟨U,hU,hNest,hCover⟩ := hDomains
  have hChoice (n : ℕ) := hKernels (U n) (hU n).1 (hU n).2.1 (hU n).2.2.1
    (hU n).2.2.2.1 (hU n).2.2.2.2.1 (hU n).2.2.2.2.2
  choose u hValue hExt hCont hBoundary hUnit hNorm using hChoice
  choose hHarm _ using hUnit
  have hUMono := monotone_nat_of_le_succ (fun n => subset_closure.trans (hNest n))
  obtain ⟨hPole,hPos,hMono⟩ := actual_normalized_dirichlet_green_family_monotone l.group (π x)
    U (fun n => (hU n).1) (fun n => (hU n).2.1) (fun n => (hU n).2.2.1)
    (fun n => (hU n).2.2.2.1) hNest u hValue hExt hCont hBoundary hHarm hNorm
  exact actual_nonnelementary_anchored_isoperimetry (Deck Γ) l x h hh hNoncyclic hBad
    ((actual_lift_total_area Γ l).trans hArea) hSides
    U (fun n => (hU n).1) (fun n => (hU n).2.1) (fun n => (hU n).2.2.1)
    hUMono hCover (fun n => (hU n).2.2.2.1) u hMono hCont hBoundary hPole hHarm hPos

/-- The same original WP limit used in (20.1) and (20.2) satisfies (X.6)
at every basepoint for each admissible deterministic level. Its finite
sides and bad-cap bound are provided by the preceding original proofs. -/
theorem exists_original_wp_irs_with_x6_anchored_isoperimetry_and_infinite_area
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
      (∀ᵐ Γ ∂η, area Γ univ = ⊤) ∧
      ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
        ∀ᵐ Γ ∂η, ∀ x : ℍ,
          let l := lifts Γ
          let _ := CoherentLift.lift_discrete (Deck Γ) l
          let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let _ := CoherentLift.lift_free (Deck Γ) l
          let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
          let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
          let A := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
          ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set Q, IsOpen D → IsConnected D →
            IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
            V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤
              (Measure.hausdorffMeasure 1 (frontier D)).toReal := by
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A T AC SB W0 MI S lam hlam
  let _ := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hDensity⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  have hGeo' := hGeo.mono (fun Γ hΓ => And.intro hΓ.2.1 hΓ.1)
  obtain ⟨_,_,hCap⟩ := actual_original_bad_cap_moment_and_anchor T MI W0 S hTopology
    quotientClassicalGeometry η hIRS lifts gs ns hs hpos hg lam hlam hDensity hAnnealed hGeo'
  refine ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo.mono (fun _ hΓ => hΓ.2.1),?_⟩
  intro h hh hUpper
  obtain ⟨_,_,_,_,hAnchor⟩ := hCap h hh hUpper
  filter_upwards [hGeo,hAnchor] with Γ hΓ hΓA
  intro x l _ _ _ Q π A
  by_cases hCyclic : IsCyclic (Deck Γ)
  · let _ := hCyclic
    have hCL : IsCyclic l.group :=
      isCyclic_of_injective l.equivalence.toMonoidHom l.equivalence.injective
    have hCoeff : anchoredIsoperimetricCoefficient h ≤ 1 := by
      unfold anchoredIsoperimetricCoefficient
      apply (div_le_iff₀ (by positivity : 0 < 2 * (1+h))).mpr
      linarith only [hh]
    refine ⟨1,le_rfl,?_⟩
    intro D hD hConn hCompact _ hSmooth _
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hCoeff).trans
      (actual_elementary_anchored_perimeter_ge_area l.group hCL D hD hConn hCompact hSmooth)
  · have hBad := native_bad_geodesic_cap_anchor_of_PSL Γ l (quotientClassicalGeometry.geometry Γ) h
      (fun Y hY => (hΓA Y hY).2)
    have hSides : HasFiniteWaistSide l.group := by
      intro c hSimple
      obtain ⟨U,⟨hFin,z,hz,hU⟩,_⟩ := hΓ.2.2 l c hSimple
      exact ⟨z,hz,hU ▸ hFin⟩
    exact actual_nonnelementary_x6_of_native_green_sources Γ l x h hh hCyclic
      hBad hΓ.2.1 hSides (hDomains Γ x hΓ.2.1) (hKernels Γ x)

/-- The original (X.6) at every physical basepoint for each admissible
deterministic level. -/
theorem exists_original_wp_irs_with_x6_anchored_isoperimetry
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
          let A := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
          ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set Q, IsOpen D → IsConnected D →
            IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
            V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤
              (Measure.hausdorffMeasure 1 (frontier D)).toReal := by
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,_,hIso⟩ :=
    exists_original_wp_irs_with_x6_anchored_isoperimetry_and_infinite_area A T AC SB W0 MI S
      hTopology lifts hDomains hKernels lam hlam
  exact ⟨η,hProb,hIRS,hAnnealed,hQuenched,hIso⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
