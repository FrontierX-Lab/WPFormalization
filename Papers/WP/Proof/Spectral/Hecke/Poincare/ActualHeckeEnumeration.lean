import Papers.WP.Proof.Spectral.Hecke.Poincare.TwoCosetEnumeration
import Papers.WP.Proof.Spectral.Hecke.Group.ActualHeckeIndexTwo

/-! Exact two-coset enumeration with the literal source inversion. Its
basepoint is the same actual I used by both original Poincare series. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeIndexTwoProof
open scoped UpperHalfPlane MatrixGroups

lemma action_B_conjugate_A (w : ℝ) :
    (MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicB w)=
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion*
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicA w)*
      ((MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion)⁻¹ := by
  rw [←map_inv,←map_mul,←map_mul,inversion_conjugate_A]

lemma twoParabolicGroup_closure_actions (w : ℝ) :
    twoParabolicGroup w=Subgroup.closure {
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicA w),
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion*
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicA w)*
      ((MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion)⁻¹} := by
  unfold twoParabolicGroup twoParabolicSLGroup
  rw [MonoidHom.map_closure,Set.image_pair,action_B_conjugate_A]

lemma heckeGroup_closure_actions (w : ℝ) :
    heckeGroup w=Subgroup.closure {
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicA w),
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion} := by
  unfold heckeGroup heckeSLGroup
  rw [MonoidHom.map_closure,Set.image_pair]

/-- Explicit actual enumeration. It assumes no Poincare convergence or
exponent property. -/
def heckeCosetEquiv (w : ℝ) (hw : 2 < w) : heckeGroup w ≃ Bool×twoParabolicGroup w := by
  refine twoCosetEquiv (heckeGroup w) (twoParabolicGroup w)
    (twoParabolicGroup_le_heckeGroup w)
    ((MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion) ?_
    inversion_action_square (inversion_action_not_mem_twoParabolic w hw) ?_
  · exact ⟨heckeInversion,Subgroup.subset_closure (Or.inr rfl),rfl⟩
  · intro x hx
    rw [heckeGroup_closure_actions] at hx
    have h:=involution_pair_two_cosets
      ((MulAction.toPermHom (SL(2,ℝ)) ℍ) (parabolicA w))
      ((MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion) inversion_action_square x hx
    rw [←twoParabolicGroup_closure_actions] at h
    exact h

lemma heckeCosetEquiv_inverse (w : ℝ) (hw : 2 < w) (b : Bool) (k : twoParabolicGroup w) :
    ((heckeCosetEquiv w hw).symm (b,k):Equiv.Perm ℍ)=
      if b then (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion*(k:Equiv.Perm ℍ)
        else (k:Equiv.Perm ℍ) := by
  cases b <;> rfl

/-- BOTH actual cosets have exactly the same I-displacements, not merely
comparable lengths with an untracked finite-index constant. -/
lemma heckeCosetEquiv_displacement (w : ℝ) (hw : 2 < w) (p : Bool×twoParabolicGroup w) :
    dist UpperHalfPlane.I (((heckeCosetEquiv w hw).symm p:Equiv.Perm ℍ) UpperHalfPlane.I)=
      dist UpperHalfPlane.I ((p.2:Equiv.Perm ℍ) UpperHalfPlane.I) := by
  rcases p with ⟨b,k⟩
  rw [heckeCosetEquiv_inverse]
  cases b
  · rfl
  · change dist UpperHalfPlane.I (heckeInversion • ((k:Equiv.Perm ℍ) UpperHalfPlane.I))=
      dist UpperHalfPlane.I ((k:Equiv.Perm ℍ) UpperHalfPlane.I)
    calc
      _=dist (heckeInversion • UpperHalfPlane.I)
          (heckeInversion • ((k:Equiv.Perm ℍ) UpperHalfPlane.I)) := by rw [inversion_fixes_I]
      _=_ := (isometry_smul ℍ heckeInversion).dist_eq _ _

end WP.V5.Spectral.HeckePoincareProof
