import Papers.WP.Proof.Local.ConformalWitness.NativeConformalReadout
import Papers.WP.Proof.Geometry.ActualFilledCurvature.Templates
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Mathlib.Probability.Martingale.Basic

/-! The ordinary Brownian Green criterion on the original complete quotient.
The Brownian law is characterized by the hyperbolic generator on that
quotient and the natural filtration of its continuous paths. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Continuous paths with infinite lifetime in the original hyperbolic quotient. -/
abbrev NativeBrownianPath := ContinuousMap ℝ≥0 (OrbitSurface Γ)

local instance nativeBrownianPathMeasurable :
    MeasurableSpace (NativeBrownianPath Γ) := borel (NativeBrownianPath Γ)

local instance nativeBrownianPathBorel : BorelSpace (NativeBrownianPath Γ) := ⟨rfl⟩

def nativeBrownianFiltration : Filtration ℝ≥0 (borel (NativeBrownianPath Γ)) :=
  Filtration.natural (fun t (w : NativeBrownianPath Γ) => w t) (fun t =>
    (continuous_eval_const t).measurable.stronglyMeasurable)

open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)
open WP.V5.Spectral.FilledCurvature (euclideanLaplacian_comp_analytic euclideanLaplacian_continuousAt)

/-- The original generator, one-half of the hyperbolic Laplacian, in the
upstairs real coordinates. -/
def upstairsBrownianGenerator (v : OrbitSurface Γ → ℝ) (z : ℍ) : ℝ :=
  z.im ^ 2 / 2 * euclideanLaplacian (realComplexLift Γ v) z

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem upstairsBrownianGenerator_deck (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    (γ : Γ) (z : ℍ) :
    upstairsBrownianGenerator Γ v (γ • z) = upstairsBrownianGenerator Γ v z := by
  let A := (γ : SL(2, ℝ))
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let F := realComplexLift Γ v
  let m := moebiusComplex g
  have hg : 0 < g.val.det := by simp [g,A]
  have hImg : m (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
    unfold m moebiusComplex
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
    rfl
  have hm : AnalyticAt ℂ m (z : ℂ) := UpperHalfPlane.analyticAt_smul hg z
  have hq : ContDiffAt ℝ 2 F (m (z : ℂ)) := hImg ▸ hv (γ • z)
  have hEq : F ∘ m =ᶠ[𝓝 (z : ℂ)] F := realComplexLift_deck_neighborhood Γ v γ z
  have hLap : euclideanLaplacian (F ∘ m) (z : ℂ) = euclideanLaplacian F (z : ℂ) := by
    have hd := hEq.fderiv (𝕜 := ℝ)
    have hDir (a : ℂ) : (fun q => fderiv ℝ (F ∘ m) q a) =ᶠ[𝓝 (z : ℂ)]
        (fun q => fderiv ℝ F q a) := hd.mono fun q h => congrArg (fun L => L a) h
    unfold euclideanLaplacian
    rw [(hDir 1).fderiv_eq, (hDir Complex.I).fderiv_eq]
  have hChain := euclideanLaplacian_comp_analytic F m (z : ℂ) hq hm
  have hWeight := WP.V5.Spectral.FilledWeightCocycle.mobius_hyperbolic_weight A z
  change 1 / z.im ^ 2 = 1 / (γ • z).im ^ 2 * ‖deriv m (z : ℂ)‖ ^ 2 at hWeight
  have hScale : z.im ^ 2 * ‖deriv m (z : ℂ)‖ ^ 2 = (γ • z).im ^ 2 := by
    field_simp [z.im_ne_zero, (γ • z).im_ne_zero] at hWeight
    linear_combination -hWeight
  rw [hLap,hImg] at hChain
  unfold upstairsBrownianGenerator
  change (γ • z).im ^ 2 / 2 * euclideanLaplacian F ((γ • z : ℍ) : ℂ) =
    z.im ^ 2 / 2 * euclideanLaplacian F (z : ℂ)
  rw [hChain,← hScale]
  ring

/-- The analytic generator descends in the actual original metric and
requires no representative-dependent choice of local operator. -/
def nativeBrownianGenerator (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) :
    OrbitSurface Γ → ℝ :=
  OrbitSurface.descend Γ (upstairsBrownianGenerator Γ v)
    (upstairsBrownianGenerator_deck Γ v hv)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] theorem nativeBrownianGenerator_projection (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) (z : ℍ) :
    nativeBrownianGenerator Γ v hv (OrbitSurface.projection Γ z) =
      upstairsBrownianGenerator Γ v z :=
  OrbitSurface.descend_projection Γ _ _ z

/-- The exact original second-order operator is continuous on C² tests. -/
theorem nativeBrownianGenerator_continuous (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) :
    Continuous (nativeBrownianGenerator Γ v hv) := by
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def,nativeBrownianGenerator_projection]
  apply ((UpperHalfPlane.continuous_im.pow 2).div_const 2).mul
  exact continuous_iff_continuousAt.mpr fun z =>
    (euclideanLaplacian_continuousAt _ (z : ℂ) (hv z)).comp
      UpperHalfPlane.continuous_coe.continuousAt

/-- Conservative Brownian motion on the actual quotient, specified by the
martingale problem on compactly supported twice continuously differentiable
tests. Each test's generator is read in every original chart. -/
structure NativeBrownianLaw where
  paths : OrbitSurface Γ → Measure (NativeBrownianPath Γ)
  isProbability (o : OrbitSurface Γ) : IsProbabilityMeasure (paths o)
  initial (o : OrbitSurface Γ) : ∀ᵐ w ∂paths o, w 0 = o
  martingaleProblem (v : OrbitSurface Γ → ℝ)
      (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
      (hSupport : HasCompactSupport v) :
    ∀ o : OrbitSurface Γ,
      let M (t : ℝ≥0) (w : NativeBrownianPath Γ) :=
        v (w t) - ∫ s in (0 : ℝ)..(t : ℝ), nativeBrownianGenerator Γ v hv (w s.toNNReal)
      Martingale M (nativeBrownianFiltration Γ) (paths o) ∧ ∀ t, Integrable (M t) (paths o)

/-- Transience for the law of the original complete hyperbolic metric. -/
def NativeBrownianTransient (B : NativeBrownianLaw Γ) : Prop :=
  ∀ (o : OrbitSurface Γ) (K : Set (OrbitSurface Γ)), IsCompact K →
    ∀ᵐ w ∂B.paths o, ∀ᶠ t : ℝ≥0 in atTop, w t ∉ K

/-- Recurrence for the same law, from every starting point. -/
def NativeBrownianRecurrent (B : NativeBrownianLaw Γ) : Prop :=
  ∀ (o : OrbitSurface Γ) (U : Set (OrbitSurface Γ)), IsOpen U → U.Nonempty →
    ∀ᵐ w ∂B.paths o, ∃ᶠ t : ℝ≥0 in atTop, w t ∈ U

/-- The normalized Green witness is on the original quotient. A bounded
remainder is taken against the fixed metric logarithmic pole. -/
def HasNormalizedPositiveGreen : Prop :=
  ∃ (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ),
    (∀ q ≠ o, 0 ≤ u q) ∧
    (∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) ∧
    (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ C)

/-- The standard probabilistic characterization of a positive Green
function. This proposition is an explicit classical premise for the same
Brownian law in both conclusions. See Grigor'yan §2.2 and Theorem 5.1. -/
def NativeBrownianGreenDichotomy (B : NativeBrownianLaw Γ) : Prop :=
  (HasNormalizedPositiveGreen Γ → NativeBrownianTransient Γ B) ∧
    (¬ HasNormalizedPositiveGreen Γ → NativeBrownianRecurrent Γ B)

/-- The explicit disk field supplies a Green witness on the actual old
surface for the ordinary Brownian dichotomy. -/
theorem actual_brownian_transient_of_filled_disc
    (B : NativeBrownianLaw Γ) (hBrownian : NativeBrownianGreenDichotomy Γ B)
    (hDisc : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) :
    NativeBrownianTransient Γ B := by
  let o := OrbitSurface.projection Γ UpperHalfPlane.I
  obtain ⟨u,h0,hH,hLog⟩ := actual_normalized_green_exists_of_filled_disk Γ o hDisc
  exact hBrownian.1 ⟨o,u,h0,hH,hLog⟩

/-- A normalized positive Green field on the old quotient excludes a
conformal plane on that same cusp filling. -/
theorem actual_brownian_recurrent_of_filled_plane
    (B : NativeBrownianLaw Γ) (hBrownian : NativeBrownianGreenDichotomy Γ B)
    (hPlane : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)) :
    NativeBrownianRecurrent Γ B := by
  apply hBrownian.2
  rintro ⟨o,u,h0,hH,hLog⟩
  exact actual_filled_not_biholomorphic_plane_of_green Γ o u hH h0
    (actual_green_field_tendsto_of_normalized_pole Γ o u hLog) hPlane

end WP.V5.Local.ConformalWitness.AnchoredHull

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (lift : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))

local instance nativeBrownianLiftDiscrete (Γ : SurfaceGroup) : DiscreteTopology (lift Γ).group :=
  CoherentLift.lift_discrete (Deck Γ) (lift Γ)

local instance nativeBrownianLiftFree (Γ : SurfaceGroup) : IsCancelSMul (lift Γ).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) (lift Γ)

/-- Brownian transience and recurrence on the original metrics of the two
native laws. The premise is the ordinary conservative Brownian law and Green
criterion, on complete original quotients and before any cusp filling. -/
theorem actual_native_brownian_dichotomy_ae_of_filled_types
    (η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup) (etaInf : Measure SurfaceGroup)
    (hFinite : ∀ lam, ∀ᵐ Γ ∂η lam,
      Nonempty (NativeFilledPoint Γ (lift Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc))
    (hEndpoint : ∀ᵐ Γ ∂etaInf,
      Nonempty (NativeFilledPoint Γ (lift Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))
    (hBrownian : ∀ Γ : SurfaceGroup,
      ∃ B : NativeBrownianLaw (lift Γ).group, NativeBrownianGreenDichotomy (lift Γ).group B) :
    ∃ B : ∀ Γ : SurfaceGroup, NativeBrownianLaw (lift Γ).group,
      (∀ lam, ∀ᵐ Γ ∂η lam, NativeBrownianTransient (lift Γ).group (B Γ)) ∧
        (∀ᵐ Γ ∂etaInf, NativeBrownianRecurrent (lift Γ).group (B Γ)) := by
  choose B hCriterion using hBrownian
  refine ⟨B,fun lam => ?_,?_⟩
  · filter_upwards [hFinite lam] with Γ hΓ
    obtain ⟨e⟩ := hΓ
    exact actual_brownian_transient_of_filled_disc (lift Γ).group (B Γ) (hCriterion Γ)
      ⟨(actual_filledLift_biholomorphism Γ (lift Γ)).trans e⟩
  · filter_upwards [hEndpoint] with Γ hΓ
    obtain ⟨e⟩ := hΓ
    exact actual_brownian_recurrent_of_filled_plane (lift Γ).group (B Γ) (hCriterion Γ)
      ⟨(actual_filledLift_biholomorphism Γ (lift Γ)).trans e⟩

end WP.V5.Local.ConformalWitness
