import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRankOne
import Mathlib.RingTheory.Ideal.IsPrincipal

/-! The true ideal-dual Proj leaves an original affine chart unchanged
where its defining ideal is invertible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))] (I : X.IdealSheafData) (U : X.affineOpens)

private abbrev R := Γ(X, U.val)

private def idealFreeRankOneOfRegularPrincipal (a : R U)
    (h : I.ideal U = Ideal.span {a}) (ha : a ∈ nonZeroDivisorsRight (R U)) :
    (R U) ≃ₗ[R U] I.ideal U :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton (R U) (R U) a)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton_eq_bot_iff.mpr ha))).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton (R := R U) (M := R U) a).trans h.symm))

/-- On the original affine open where the defining ideal is freely generated
by a regular element, the Cartier pullback of the global Proj is the identity
up to the canonical base isomorphism. -/
theorem actualIdealDualRelativeProj_regularPrincipalChart_isIso (a : R U)
    (h : I.ideal U = Ideal.span {a}) (ha : a ∈ nonZeroDivisorsRight (R U)) :
    IsIso (pullback.snd (actualIdealDualRelativeProj_toBase I) U.property.fromSpec) := by
  let e := idealFreeRankOneOfRegularPrincipal I U a h ha
  let d : Module.Dual (R U) (I.ideal U) ≃ₗ[R U] R U :=
    (LinearEquiv.congrLeft (R U) (R U) e.symm).trans (LinearMap.ringLmapEquivSelf (R U) (R U) (R U))
  have hProj : IsIso (actualAffineIdealDualProj_toBase I U) := intrinsicSymmetricProj_toBase_isIso_of_rankOne d
  have hCart := actualIdealDualRelativeProj_chart_isPullback I U
  have hComp : IsIso (hCart.isoPullback.hom ≫ pullback.snd (actualIdealDualRelativeProj_toBase I) U.property.fromSpec) := by
    rw [hCart.isoPullback_hom_snd]
    exact hProj
  exact IsIso.of_isIso_comp_left hCart.isoPullback.hom _

omit [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))] in
private theorem ideal_top_of_disjoint_support
    (h : Disjoint (I.support : Set X) (U.val : Set X)) : I.ideal U = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  have hDisj := I.coe_support_inter U
  have hImage := U.property.fromSpec_image_zeroLocus (I.ideal U)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : U.property.fromSpec x ∈ X.zeroLocus (U := U.val) (I.ideal U) ∩ (U.val : Set X) := by
    rw [← hImage]
    exact ⟨x, hx, rfl⟩
  rw [← hDisj, Set.disjoint_iff_inter_eq_empty.mp h] at hx'
  exact hx'

/-- On every original affine open disjoint from the actual support of the
marking ideal, the canonical contraction is an isomorphism. -/
theorem actualIdealDualRelativeProj_offSupportChart_isIso
    (h : Disjoint (I.support : Set X) (U.val : Set X)) :
    IsIso (pullback.snd (actualIdealDualRelativeProj_toBase I) U.property.fromSpec) :=
  actualIdealDualRelativeProj_regularPrincipalChart_isIso I U 1
    ((ideal_top_of_disjoint_support I U h).trans Ideal.span_singleton_one.symm) (one_mem _)

end WP.AlgebraicGeometry.MarkedCurves
