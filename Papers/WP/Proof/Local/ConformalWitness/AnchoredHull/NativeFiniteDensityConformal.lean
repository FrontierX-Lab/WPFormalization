import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalBadCapAnchorAssembly
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeConformalAllCases
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalLimit

/-! The positive finite-density conformal and Brownian conclusions are on
the same original WP limit. The remaining inputs are ordinary topology,
Dirichlet existence and Brownian potential theory. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Manifold ContDiff
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.BasedCarrier WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Topology.StandardOrientable WP.V5.MeasuredGeometry WP.V5.Local.HyperbolicLaw

section ClassicalDomainData
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ)

local instance : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- Ordinary smooth connected exhaustion on an actual old quotient. -/
def NativeSmoothDomainExhaustion : Prop :=
  ∃ U : ℕ → Set Q,
    (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧ π x ∈ U n ∧
      (frontier (U n)).Nonempty ∧ HasNativeSmoothBoundary l.group (U n)) ∧
    (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ

/-- Ordinary finite-domain Dirichlet Green existence, with its unit
logarithmic normalization and actual original quotient Laplacian. -/
def NativeFiniteDirichletGreenSource : Prop :=
  ∀ U : Set Q, IsOpen U → IsConnected U → IsCompact (closure U) → π x ∈ U →
    (frontier U).Nonempty → HasNativeSmoothBoundary l.group U →
    ∃ u : Q → ℝ, u (π x) = 0 ∧ (∀ q ∉ U, u q = 0) ∧ ContinuousOn u (closure U \ {π x}) ∧
      (∀ q ∈ frontier U, u q = 0) ∧
      (∃ hH : ∀ z : ℍ, π z ∈ U \ {π x} →
        HarmonicAt (realComplexLift l.group u) (z : ℂ), HasGreenUnitSource l.group U (π x) u hH) ∧
      ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x), |u q - actualGreenLogPole l.group (π x) q| ≤ B

end ClassicalDomainData

/-- The admissible anchoring level at a positive cusp density is positive. -/
theorem positive_cap_level (lam : ℝ) (hlam : 0 < lam) :
    0 < capSubcriticalExponent lam / (4 * Real.pi) := by
  have hX : 0 < localX lam ∧ localX lam < WP.xCritical := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rwa [show 2*(lam/2)=lam by ring] at h
  have hξ : 0 < capSubcriticalExponent lam :=
    Real.log_pos ((lt_div_iff₀ hX.1).mpr (by simpa only [one_mul] using hX.2))
  exact div_pos hξ (by positivity)

/-- Original finite-density geometry on the same rooted subgroup as
the conformal and Brownian conclusions. -/
def OriginalFinitePhaseGeometry (Γ : SurfaceGroup) : Prop :=
  (∀ (K : Set (OrbitSurface Γ)), IsCompact K →
    ∀ (B : Set K) (g b : ℕ),
      Nonempty (WP.Topology.StandardOrientable.PairModel K B g b) → g = 0) ∧
  area Γ univ = ⊤ ∧
  ∀ l : SL2Lift (Deck Γ),
    let _ := CoherentLift.lift_discrete (Deck Γ) l
    let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ := CoherentLift.lift_free (Deck Γ) l
    ∀ c : Classes.Primitive l.group,
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃! U : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group),
        WP.Geometry.HyperbolicModel.OrbitSurface.area l.group U ≠ ⊤ ∧
          ∃ x ∉ Classes.trace l.group c, U = connectedComponentIn (Classes.trace l.group c)ᶜ x

/-- The positive finite-density branch of Theorem 20.2. The sampled
group law also satisfies the original annealed and quenched conclusions
of Theorem 20.1. The same physical cap mean supplies its simultaneous
anchor and the finished cusp filling and Brownian transience. -/
theorem exists_original_wp_irs_with_geometry_filled_disc_and_transience
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hCapping : PlanarBoundaryCapping)
    (hDomains : ∀ Γ : SurfaceGroup, area Γ univ = ⊤ →
      NativeSmoothDomainExhaustion Γ (lifts Γ) UpperHalfPlane.I)
    (hKernels : ∀ Γ : SurfaceGroup, NativeFiniteDirichletGreenSource Γ (lifts Γ) UpperHalfPlane.I)
    (B : ∀ Γ : SurfaceGroup,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianLaw (lifts Γ).group)
    (hBrownian : ∀ Γ,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianGreenDichotomy (lifts Γ).group (B Γ))
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, OriginalFinitePhaseGeometry Γ ∧
        let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
        Nonempty (NativeFilledPoint Γ (lifts Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ∧
          NativeBrownianTransient (lifts Γ).group (B Γ) := by
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A T AC SB W0 MI S lam hlam
  let := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hdens⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  let h := capSubcriticalExponent lam / (4 * Real.pi)
  have hh : 0 < h := positive_cap_level lam hlam
  have hGeo' : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (B : Set Z) (g m : ℕ), Nonempty (PairModel Z B g m) → g = 0 :=
    hGeo.mono (fun Γ hΓ => ⟨hΓ.2.1,hΓ.1⟩)
  obtain ⟨_,_,hCap⟩ := actual_original_bad_cap_moment_and_anchor T MI W0 S hTopology
    quotientClassicalGeometry η hIRS lifts gs ns hs hpos hg lam hlam hdens hAnnealed hGeo'
  obtain ⟨_,_,_,_,ha⟩ := hCap h hh le_rfl
  refine ⟨η,hProb,hIRS,hAnnealed,hQuenched,?_⟩
  filter_upwards [ha,hGeo] with Γ hΓA hΓ
  let l := lifts Γ
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  have hBad := native_bad_geodesic_cap_anchor_of_PSL Γ l (quotientClassicalGeometry.geometry Γ) h
    (fun Y hY => (hΓA Y hY).2)
  have hSides : HasFiniteWaistSide l.group := by
    intro c hSimple
    obtain ⟨U,⟨hFin,x,hx,hU⟩,_⟩ := hΓ.2.2 l c hSimple
    exact ⟨x,hx,hU ▸ hFin⟩
  refine ⟨hΓ, ?_⟩
  exact actual_native_filled_disc_and_brownian_of_cap_sources Γ l UpperHalfPlane.I
    hCapping h hh hΓ.2.1 hΓ.1 hSides (fun _ => hBad) (hDomains Γ hΓ.2.1) (hKernels Γ) (B Γ) (hBrownian Γ)

/-- The positive finite-density branch of Theorem 20.2. The sampled
group law also satisfies the original annealed and quenched conclusions
of Theorem 20.1. The same physical cap mean supplies its simultaneous
anchor and the finished cusp filling and Brownian transience. -/
theorem exists_original_wp_irs_with_filled_disc_and_transience
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hCapping : PlanarBoundaryCapping)
    (hDomains : ∀ Γ : SurfaceGroup, area Γ univ = ⊤ →
      NativeSmoothDomainExhaustion Γ (lifts Γ) UpperHalfPlane.I)
    (hKernels : ∀ Γ : SurfaceGroup, NativeFiniteDirichletGreenSource Γ (lifts Γ) UpperHalfPlane.I)
    (B : ∀ Γ : SurfaceGroup,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianLaw (lifts Γ).group)
    (hBrownian : ∀ Γ,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianGreenDichotomy (lifts Γ).group (B Γ))
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η,
        let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
        Nonempty (NativeFilledPoint Γ (lifts Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ∧
          NativeBrownianTransient (lifts Γ).group (B Γ) := by
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hPhase⟩ :=
    exists_original_wp_irs_with_geometry_filled_disc_and_transience A T AC SB W0 MI S hTopology
      lifts hCapping hDomains hKernels B hBrownian lam hlam
  exact ⟨η,hProb,hIRS,hAnnealed,hQuenched,hPhase.mono (fun _ h => h.2)⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
