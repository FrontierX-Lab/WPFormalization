import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspLifts
import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.ActualThirdCuff
import Papers.WP.Proof.Spectral.Funnel.UnframedPair.ActualPSLNormalization

/-! Own application of the single ordinary trace dictionary: ONE actual
PSL conjugator for the entire source group AND its original physical cuff. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Spectral WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.UnframedPairProof
open WP.V5.Spectral.NativeCoreConjugacyProof WP.V5.Spectral.HeckePoincareProof
open WP.V5.Spectral.ConjugateExponentProof
open scoped UpperHalfPlane MatrixGroups

/-- This source has actual marked geometry, not numerical native021 labels.
The positive cuff is the ORIGINAL labelled peripheral P2, up to its true
unoriented conjugacy class; no AB/frontier assertion is assumed. -/
theorem marked_two_cusp_conjugacy (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i, 0 < x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    ∃ C : PSL2,
      (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
        (sourceParabolicAtWaist (x 0) (hx 0)).val.group ∧
      ∃ d : PSL2, d∈(sourceParabolicAtWaist (x 0) (hx 0)).val.group ∧
        (C*rho.val.hom (P.generator 2)*C⁻¹=
          d*(QuotientGroup.mk (parabolicA (2*Real.cosh (x 0/4))*parabolicB (2*Real.cosh (x 0/4))):PSL2)*d⁻¹ ∨
        C*rho.val.hom (P.generator 2)*C⁻¹=
          d*(QuotientGroup.mk (parabolicA (2*Real.cosh (x 0/4))*parabolicB (2*Real.cosh (x 0/4))):PSL2)⁻¹*d⁻¹) := by
  obtain ⟨X,Y,Z,hImage,hXYZ,hX,hY,hZ,r,hPeripheral⟩:=marked_two_cusp_lifts R P pants x rho
  let w:=2*Real.cosh (x 0/4)
  have hw : 2 < w:=source_waist_parameter_gt_two (x 0) (hx 0)
  have hXYinv : X*Y=Z⁻¹ := by
    calc
      X*Y=((X*Y)*Z)*Z⁻¹ := by group
      _=Z⁻¹ := by rw [hXYZ,one_mul]
  have hXY : Matrix.trace (X*Y).val=2-w^2 := by
    rw [hXYinv,WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv,hZ]
    have hd:=Real.cosh_two_mul (x 0/4)
    have hi:=Real.cosh_sq_sub_sinh_sq (x 0/4)
    rw [show 2*(x 0/4)=x 0/2 by ring] at hd
    dsimp only [w]
    nlinarith
  obtain ⟨c,_,hGroup,d,hd,hCuff⟩:=actual_third_cuff_class X Y Z w (by linarith) hX hY hXY hXYZ
  let pi : SL(2,ℝ) →* PSL2:=QuotientGroup.mk' (Subgroup.center SL(2,ℝ))
  let C:PSL2:=pi c
  let D:PSL2:=pi d
  let Q:PSL2:=C*rho.val.hom r*C⁻¹
  let A:PSL2:=pi (parabolicA w*parabolicB w)
  have hMap : (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist (x 0) (hx 0)).val.group := by
    rw [hImage]
    change ((Subgroup.closure {X,Y}).map (QuotientGroup.mk' (Subgroup.center SL(2,ℝ)))).map
      (MulAut.conj (QuotientGroup.mk c : PSL2)).toMonoidHom=_
    rw [project_conjugated_subgroup,hGroup]
    exact (sourcePSLHom_range w).symm
  have hD : D∈(sourceParabolicAtWaist (x 0) (hx 0)).val.group := by
    change pi d∈(sourcePSLHom w).range
    rw [sourcePSLHom_range]
    exact ⟨d,hd,rfl⟩
  have hQ : Q∈(sourceParabolicAtWaist (x 0) (hx 0)).val.group := by
    rw [←hMap]
    exact ⟨rho.val.hom r,⟨r,rfl⟩,rfl⟩
  have htQ : C*(pi Z)*C⁻¹=Q*(C*rho.val.hom (P.generator 2)*C⁻¹)*Q⁻¹ ∨
      C*(pi Z)*C⁻¹=Q*(C*rho.val.hom (P.generator 2)*C⁻¹)⁻¹*Q⁻¹ := by
    rcases hPeripheral with h|h
    · left
      change C*(QuotientGroup.mk Z:PSL2)*C⁻¹=_
      rw [h]
      dsimp only [Q]
      group
    · right
      change C*(QuotientGroup.mk Z:PSL2)*C⁻¹=_
      rw [h]
      dsimp only [Q]
      group
  have htD : C*(pi Z)*C⁻¹=D*A*D⁻¹ ∨ C*(pi Z)*C⁻¹=D*A⁻¹*D⁻¹ := by
    rcases hCuff with h|h
    · left
      simpa only [C,D,A,map_mul,map_inv] using congrArg pi h
    · right
      simpa only [C,D,A,map_mul,map_inv] using congrArg pi h
  refine ⟨C,hMap,Q⁻¹*D,(sourceParabolicAtWaist (x 0) (hx 0)).val.group.mul_mem
    ((sourceParabolicAtWaist (x 0) (hx 0)).val.group.inv_mem hQ) hD,?_⟩
  exact solve_peripheral_conjugacy _ _ A Q D htQ htD

theorem marked_two_cusp_exponent (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i, 0 < x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    surfaceCriticalExponent (BorderedWP.markedImage rho)=heckeExponent (2*Real.cosh (x 0/4)) := by
  obtain ⟨C,hC,_⟩:=marked_two_cusp_conjugacy R P pants x hx rho
  exact conjugate_waist_exponent _ C (x 0) (hx 0) hC

end WP.V5.Spectral.MarkedTwoCuspProof
