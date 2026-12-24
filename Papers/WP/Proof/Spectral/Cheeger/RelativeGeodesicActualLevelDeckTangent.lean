import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLevelOrientedTangent
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLevels
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius

/-! The oriented level tangent agrees on the original overlapping lifts. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving

lemma fderiv_eq_at_closure_of_open_agreement (f g : ℂ → ℝ) (z : ℂ) (U : Set ℂ)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (hU : IsOpen U) (hz : z ∈ closure U) (hEq : EqOn f g U) :
    fderiv ℝ f z = fderiv ℝ g z := by
  have hcf := (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hcg := (hg.fderiv_right (m := 0) (by simp)).continuousAt
  have : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[U] z)
    hcf.continuousWithinAt hcg.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hEq hy

/-- The canonical Poincaré-oriented vector of the original scalar lift. -/
def actualPoincareLevelTangent (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  z.im ^ 2 • orientedLevelTangent (fderiv ℝ f z)

/-- The actual Poincaré-oriented tangent is smooth in the original
upstairs scalar coordinates. -/
theorem actualPoincareLevelTangent_contDiffAt (f : ℂ → ℝ) (z : ℂ)
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (actualPoincareLevelTangent f) z := by
  have hD := hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  have h1 := hD.clm_apply (g := fun _ => (1 : ℂ)) contDiffAt_const
  have hI := hD.clm_apply (g := fun _ => Complex.I) contDiffAt_const
  have hz : ContDiffAt ℝ ∞ (fun w : ℂ => w.im ^ 2) z :=
    Complex.imCLM.contDiff.contDiffAt.pow 2
  have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp z hI.neg).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z h1).mul (contDiffAt_const (c := Complex.I)))
  have he : orientedLevelTangent ∘ fderiv ℝ f =
      fun w => ((-(fderiv ℝ f w Complex.I) : ℝ) : ℂ) +
        ((fderiv ℝ f w 1 : ℝ) : ℂ) * Complex.I := by
    funext w
    exact (Complex.re_add_im (orientedLevelTangent (fderiv ℝ f w))).symm
  change ContDiffAt ℝ ∞ (fun w => w.im ^ 2 • ((orientedLevelTangent ∘ fderiv ℝ f) w)) z
  rw [he]
  exact hz.smul h

/-- The tangent descends across the original oriented deck change, including
each point on the actual physical boundary as a limit of interior lifts. -/
theorem actualPoincareLevelTangent_deck (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (hclosure : closure (interior C) = C)
    (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet)
    (heq : ∀ (γ : Γ) (w : ℍ), w ∈ C → f (γ • w : ℍ) = f w)
    (γ : Γ) (z : ℍ) (hz : z ∈ C) :
    fderiv ℝ (mobiusComplex (γ : SL(2, ℝ))) (z : ℂ) (actualPoincareLevelTangent f z) =
      actualPoincareLevelTangent f (γ • z : ℍ) := by
  let P := (γ : SL(2, ℝ))
  let M := mobiusComplex P
  let Z := (z : ℂ)
  let g := f ∘ M
  have ho : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hM : AnalyticAt ℂ M Z := UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) z
  have hfZ : ContDiffAt ℝ ∞ f Z := hf.contDiffAt (ho.mem_nhds z.im_pos)
  have hMAt (w : ℍ) : M (w : ℂ) = ((γ • w : ℍ) : ℂ) := by
    dsimp only [M, P, mobiusComplex]
    rw [UpperHalfPlane.ofComplex_apply]
    rfl
  have hMZ : M Z = ((γ • z : ℍ) : ℂ) := hMAt z
  have hfM : ContDiffAt ℝ ∞ f (M Z) := by
    rw [hMZ]
    exact hf.contDiffAt (ho.mem_nhds (γ • z).im_pos)
  have hgZ : ContDiffAt ℝ ∞ g Z := hfM.comp Z (hM.contDiffAt.restrict_scalars ℝ)
  let U := ((↑) : ℍ → ℂ) '' interior C
  have hU : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have hzU : Z ∈ closure U := mem_closure_image UpperHalfPlane.continuous_coe.continuousAt
    (by rwa [hclosure])
  have hgrad := fderiv_eq_at_closure_of_open_agreement f g Z U hfZ hgZ hU hzU (by
    rintro _ ⟨w, hw, rfl⟩
    change f (w : ℂ) = f (M (w : ℂ))
    rw [hMAt]
    exact (heq γ w (interior_subset hw)).symm)
  have hder := (hfM.differentiableAt (by simp)).hasFDerivAt.comp Z
    (hM.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hMD := (hM.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  let D := fderiv ℂ M Z
  let L := fderiv ℝ f (M Z)
  have hgrad' : fderiv ℝ f Z = L.comp (D.restrictScalars ℝ) :=
    hgrad.trans hder.fderiv
  have hd1 : D 1 = deriv M Z := by
    change fderiv ℂ M Z 1 = deriv M Z
    rw [hM.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
    simp
  have hscale : z.im ^ 2 * Complex.normSq (D 1) = (γ • z).im ^ 2 := by
    have hW := mobius_hyperbolic_weight P z
    rw [Complex.normSq_eq_norm_sq, hd1]
    change z.im ^ 2 * ‖deriv (mobiusComplex P) (z : ℂ)‖ ^ 2 = (P • z).im ^ 2
    field_simp [z.im_ne_zero, (P • z).im_ne_zero] at hW
    nlinarith only [hW]
  rw [← hMZ]
  change fderiv ℝ M Z (Z.im ^ 2 • orientedLevelTangent (fderiv ℝ f Z)) =
    (M Z).im ^ 2 • orientedLevelTangent (fderiv ℝ f (M Z))
  rw [hMD, hgrad', map_smul]
  change Z.im ^ 2 • D (orientedLevelTangent (L.comp (D.restrictScalars ℝ))) =
    (M Z).im ^ 2 • orientedLevelTangent L
  rw [orientedLevelTangent_conformal_change, smul_smul]
  change (z.im ^ 2 * Complex.normSq (D 1)) • orientedLevelTangent L =
    (M Z).im ^ 2 • orientedLevelTangent L
  rw [hscale, hMZ]
  rfl

end WP.Spectral.RelativeGeodesic
