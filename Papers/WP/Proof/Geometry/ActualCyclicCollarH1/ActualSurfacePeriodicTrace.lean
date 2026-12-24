import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicFermiDescent
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

/-! The original quotient function supplies its true periodic Fermi pullback.
No independent periodicity datum is added: signed powers of the actual deck
matrix act by exactly their physical longitudinal shift. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Task2.CriticalMoving

theorem actual_frame_fermi_zpow (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (n : ℤ) (p : Plane) :
    A ^ n • (conjugator A hA • fermiPoint p.1 (translationLength A * p.2)) =
      conjugator A hA • fermiPoint p.1 (translationLength A * (p.2 + (n : ℝ))) := by
  apply (axialFermiChart A hA).injective
  rw [axialFermiChart_zpow, axialFermiChart_frame A hA p]
  exact (axialFermiChart_frame A hA (p.1, p.2 + (n : ℝ))).symm

theorem actual_quotient_Fermi_periodic (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) :
    cylinderPeriodic (complexConjugatedFermiPullback Γ u (conjugator gamma hgamma)
      (translationLength gamma)) := by
  intro r theta
  unfold complexConjugatedFermiPullback
  have hframe := actual_frame_fermi_zpow gamma hgamma 1 (r, theta)
  simp only [zpow_one, Int.cast_one] at hframe
  rw [← hframe]
  exact congrArg u (OrbitSurface.projection_smul Γ gamma _)

theorem contDiff_complexConjugatedFermiPullback (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell : ℝ) :
    ContDiff ℝ 1 (complexConjugatedFermiPullback Γ u A ell) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let F := ActualPDE.zeroExtendedLift Γ u
  let G := F ∘ moebiusComplex g
  let q := G ∘ Complex.equivRealProdCLM.symm
  have hg : 0 < g.val.det := by simp [g]
  have hmob : ContDiffOn ℝ 1 (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have ha : ContDiffAt ℂ 1 (moebiusComplex g) z :=
      (UpperHalfPlane.analyticAt_smul hg (⟨z, hz⟩ : ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  have hG : ContDiffOn ℝ 1 G UpperHalfPlane.upperHalfPlaneSet :=
    hu.comp hmob (fun z _ => (g • UpperHalfPlane.ofComplex z).im_pos)
  have hq : ContDiffOn ℝ 1 q upperPlane :=
    hG.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)
  have hvOn : ContDiffOn ℝ 1 (fun p => q (fermiPlane ell p)) univ :=
    hq.comp (original_contDiff_fermiPlane ell).contDiffOn
      (fun p _ => (fermiPoint p.1 (ell * p.2)).im_pos)
  have hfun : (fun p => q (fermiPlane ell p)) = complexConjugatedFermiPullback Γ u A ell := by
    funext p
    change F (moebiusComplex g (Complex.equivRealProdCLM.symm (fermiPlane ell p))) = _
    change F (moebiusComplex g ((fermiPoint p.1 (ell * p.2)) : ℂ)) = _
    simp only [moebiusComplex, UpperHalfPlane.ofComplex_apply]
    exact actual_complex_lift_projection Γ u (A • fermiPoint p.1 (ell * p.2))
  rw [hfun] at hvOn
  exact contDiffOn_univ.mp hvOn

end WP.V5.Stage1.FermiCollar
