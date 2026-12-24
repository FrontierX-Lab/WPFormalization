import Papers.WP.Proof.Geometry.SimpleOrbitalFunctional.Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical Topology
universe u v
namespace WP.V5.Stage1.SimpleFunctional
open Set Filter MeasureTheory WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.PositivePlanar

/-- The literal integrand in the source SIMPLE term, before the original
lambda/(P*x) prefactor. The same geometric planar cap and all repetition
weights are retained. -/
def sourceIntegrand (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (L : ℝ) : ℝ :=
  L*boundaryFactor (densityY lam) L*(planarCapSeries P G L (XR (densityY lam))).re*
    simpleWaistWeight W L

lemma fullLimit_eq_source (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) :
    fullLimit P G lam W=lam/((2*Real.pi^2)*XR (densityY lam))*
      ∫L in Ioi (0 : ℝ),sourceIntegrand P G lam W L := by
  unfold fullLimit
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun L => by
    unfold limitIntegrand positivePlanarDensity sourceIntegrand
    ring

/-- Finiteness of the actual unscaled source integral follows from the
proved full-limit integrability and the genuine positive saddle, internally. -/
theorem source_integrand_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (lam : ℝ) (hlam : 0<lam) :
    IntegrableOn (sourceIntegrand P G lam W) (Ioi (0 : ℝ)) := by
  let A : ℝ := lam/((2*Real.pi^2)*XR (densityY lam))
  have hA : A≠0 := div_ne_zero hlam.ne' (mul_ne_zero (by positivity) (positive_parent_mem lam hlam).1.ne')
  have hi := (full_limit_integrable P G lam hlam W hsmooth hsupport heven).div_const A
  apply hi.congr
  exact Eventually.of_forall fun L => by
    have hid : limitIntegrand P G lam W L=A*sourceIntegrand P G lam W L := by
      unfold limitIntegrand positivePlanarDensity sourceIntegrand
      dsimp [A]
      ring
    change limitIntegrand P G lam W L/A=sourceIntegrand P G lam W L
    rw [hid,mul_div_cancel_left₀ _ hA]


/-- COMPLETE SIMPLE finite/continuous clause only. This does not claim the
nonsimple carrier term or the whole orbital functional. -/
theorem simple_functional_finite_continuous (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) :
    (∀lam : ℝ,0<lam → IntegrableOn (sourceIntegrand P G lam W) (Ioi (0 : ℝ))) ∧
    ContinuousOn (fun lam => fullLimit P G lam W) (Ioi (0 : ℝ)) ∧
    (∀a b : ℝ,0<a → UniformContinuousOn (fun lam => fullLimit P G lam W) (Icc a b)) := by
  exact ⟨fun lam hlam => source_integrand_integrable P G W hsmooth hsupport heven lam hlam,
    fullLimit_continuousOn P G W hsmooth hsupport heven,
    fun a b ha => fullLimit_uniformContinuousOn_compact P G W hsmooth hsupport heven a b ha⟩

end WP.V5.Stage1.SimpleFunctional
