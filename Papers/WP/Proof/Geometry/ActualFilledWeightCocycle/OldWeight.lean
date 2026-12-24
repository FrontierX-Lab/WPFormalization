import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.DeckGerm
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspRelative Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Literal modified metric coefficient in every ORIGINAL old quotient
chart. The inverse point is the same original upper-plane projection. -/
def oldWeight (z : ℂ) : ℝ :=
  oldModifiedFactor C (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))/z.im^2

lemma oldWeight_positive (z : ℂ) (hz : 0 < z.im) : 0 < oldWeight C z :=
  div_pos (oldModifiedFactor_positive C _) (sq_pos_of_pos hz)

lemma oldWeight_smoothAt (z : ℂ) (hz : 0 < z.im) : ContDiffAt ℝ (⊤:ℕ∞) (oldWeight C) z := by
  have hupper := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex hz)).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hproj := (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection C.lift.group (UpperHalfPlane.ofComplex z))).of_le
    (show (⊤:ℕ∞) ≤ (ω:ℕ∞ω) by simp)
  have hF := (oldModifiedFactor_smooth C _).comp z (hproj.comp z hupper)
  exact hF.contDiffAt.div (Complex.imCLM.contDiff.contDiffAt.pow 2) (pow_ne_zero _ hz.ne')

section

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (F : OrbitSurface Γ → ℝ)

/-- A scalar multiplier in the literal native hyperbolic chart. -/
def oldWeightFromFactor (z : ℂ) : ℝ :=
  F (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)) / z.im^2

/-- Exact complete old-to-old metric cocycle, using the ACTUAL deck germ
and the already formalized SL derivative, for the full original overlap. -/
theorem old_old_weight_cocycle_from_factor (p q : OrbitSurface Γ) (z : ℂ)
    (hz : z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    oldWeightFromFactor Γ F z = oldWeightFromFactor Γ F ((chartAt ℂ q) ((chartAt ℂ p).symm z)) *
      ‖deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) z‖^2 := by
  have hp : z ∈ (chartAt ℂ p).target := hz.1
  have hq : (chartAt ℂ p).symm z ∈ (chartAt ℂ q).source := hz.2
  have hzpos := oldChart_target_im Γ p z hp
  let w := UpperHalfPlane.ofComplex z
  have hcoe : (w:ℂ) = z := by
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hzpos)
  have hsource : OrbitSurface.projection Γ w ∈ (chartAt ℂ q).source := by
    rwa [oldChart_inverse Γ p z] at hq
  obtain ⟨gamma,hgerm⟩ := oldChart_projection_deck_germ Γ q w hsource
  have htransition : ((chartAt ℂ p).symm.trans (chartAt ℂ q) : ℂ → ℂ) =ᶠ[𝓝 z]
      mobiusComplex (gamma:SL(2,ℝ)) := by
    simpa only [OpenPartialHomeomorph.coe_trans,Function.comp_def,oldChart_inverse,hcoe] using hgerm
  have hval : (chartAt ℂ q) ((chartAt ℂ p).symm z) = mobiusComplex (gamma:SL(2,ℝ)) z :=
    htransition.self_of_nhds
  have hpoint : OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (mobiusComplex (gamma:SL(2,ℝ)) z)) =
      OrbitSurface.projection Γ w := by
    change OrbitSurface.projection Γ
      (UpperHalfPlane.ofComplex ((gamma:SL(2,ℝ)) • w : ℍ)) = _
    rw [UpperHalfPlane.ofComplex_apply]
    exact OrbitSurface.projection_smul Γ gamma w
  rw [hval,htransition.deriv_eq,oldWeightFromFactor,oldWeightFromFactor,hpoint]
  have hmetric := congrArg (fun a : ℝ => F (OrbitSurface.projection Γ w)*a)
    (mobius_hyperbolic_weight (gamma:SL(2,ℝ)) w)
  change F (OrbitSurface.projection Γ w)/z.im^2 =
    F (OrbitSurface.projection Γ w)/(mobiusComplex (gamma:SL(2,ℝ)) z).im^2 *
      ‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2
  have him : w.im = z.im := congrArg Complex.im hcoe
  have hmob : (mobiusComplex (gamma:SL(2,ℝ)) z).im = ((gamma:SL(2,ℝ)) • w).im := rfl
  simpa only [hcoe,him,hmob,div_eq_mul_inv,one_mul,mul_assoc] using hmetric

end

/-- Exact complete old-to-old metric cocycle, using the ACTUAL deck germ
and the already formalized SL derivative, for the full original overlap. -/
theorem old_old_weight_cocycle (p q : OrbitSurface C.lift.group) (z : ℂ)
    (hz : z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    oldWeight C z = oldWeight C ((chartAt ℂ q) ((chartAt ℂ p).symm z)) *
      ‖deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) z‖^2 :=
  old_old_weight_cocycle_from_factor C.lift.group (oldModifiedFactor C) p q z hz
end WP.V5.Spectral.FilledWeightCocycle
