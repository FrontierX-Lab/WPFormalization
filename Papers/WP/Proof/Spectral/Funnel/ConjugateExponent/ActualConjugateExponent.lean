import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.DisplacementBasepoint
import Papers.WP.Proof.Spectral.Hecke.Poincare.SurfaceSeriesComparison

/-! One actual PSL conjugator induces a literal group equivalence and
preserves the actual Poincare convergence set. No exponent formula is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.HeckePoincareProof
open scoped UpperHalfPlane MatrixGroups

def conjugateDeckEquiv (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    Gamma.val.group ≃* Lambda.val.group :=
  ((MulAut.conj C).subgroupMap Gamma.val.group).trans (MulEquiv.subgroupCongr hC)

lemma conjugateDeckEquiv_coe (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (g : Gamma.val.group) :
    (conjugateDeckEquiv Gamma Lambda C hC g : PSL2)=C*(g:PSL2)*C⁻¹ := rfl

lemma conjugate_displacement (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (g : Gamma.val.group) :
    dist UpperHalfPlane.I ((conjugateDeckEquiv Gamma Lambda C hC g : PSL2) • UpperHalfPlane.I)=
      dist (C⁻¹ • UpperHalfPlane.I) ((g:PSL2) • (C⁻¹ • UpperHalfPlane.I)) := by
  rw [conjugateDeckEquiv_coe]
  calc
    _=dist (C • (C⁻¹ • UpperHalfPlane.I))
        (C • ((g:PSL2) • (C⁻¹ • UpperHalfPlane.I))) := by
      simp only [smul_smul,mul_inv_cancel,one_smul,mul_assoc]
    _=_ := (isometry_smul ℍ C).dist_eq _ _

/-- Every real exponent; group correspondence is literal conjugation. -/
theorem surface_poincare_conjugate_iff (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (z : ℝ) :
    surfacePoincareConverges Lambda z ↔ surfacePoincareConverges Gamma z := by
  unfold surfacePoincareConverges
  rw [←(conjugateDeckEquiv Gamma Lambda C hC).toEquiv.summable_iff]
  change (Summable (fun g : Gamma.val.group => Real.exp (-z*dist UpperHalfPlane.I
    ((conjugateDeckEquiv Gamma Lambda C hC g : PSL2) • UpperHalfPlane.I)))) ↔ _
  simp only [conjugate_displacement]
  exact summable_displacement_basepoint_iff (fun g : Gamma.val.group => fun x : ℍ => (g:PSL2) • x)
    (fun g => isometry_smul ℍ (g:PSL2)) (C⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I z

/-- Equality of the independently defined literal sInf abscissas. -/
theorem surface_exponent_conjugate (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    surfaceCriticalExponent Lambda=surfaceCriticalExponent Gamma := by
  have hs : {z : ℝ | 0 ≤ z ∧ surfacePoincareConverges Lambda z}=
      {z : ℝ | 0 ≤ z ∧ surfacePoincareConverges Gamma z} :=
    Set.ext fun z => and_congr_right fun _ => surface_poincare_conjugate_iff Gamma Lambda C hC z
  exact congrArg sInf hs

/-- Concrete normal group-conjugacy applications now inherit the genuine
source exponent. Physical native021 marking is still a separate obligation. -/
theorem conjugate_waist_exponent (Gamma : SurfaceGroup) (C : PSL2) (s : ℝ) (hs : 0 < s)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=(WP.V5.Spectral.FunnelPingPongProof.sourceParabolicAtWaist s hs).val.group) :
    surfaceCriticalExponent Gamma=WP.V5.Task2.CriticalMoving.heckeExponent (2*Real.cosh (s/4)) :=
  (surface_exponent_conjugate Gamma _ C hC).symm.trans (actual_waist_surface_exponent s hs)

end WP.V5.Spectral.ConjugateExponentProof
