import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjAffineFlatChange
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRankOne
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Pointwise flat source charts of the actual ideal-dual projectivization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- A Cartesian flat chart of the actual contraction supplies a flat source
chart of its composite projection through an actual lifted point. -/
theorem actualFlatCartesianChart_of_pointLift
    {P E A X C : Scheme.{0}} (j : P ⟶ E) (k : P ⟶ A) (c : E ⟶ X) (a : A ⟶ X) (f : X ⟶ C)
    [Flat a] (h : IsPullback j k c a) (x : E) (z : A) (hz : a z = c x) (hFlat : Flat (k ≫ a ≫ f)) :
    ∃ (p : P), j p = x ∧ Flat j ∧ Flat (j ≫ c ≫ f) := by
  obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) x z hz.symm
  let t := h.isoPullback.inv y
  have ht : j t = x := by
    change j (h.isoPullback.inv y) = x
    rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
    exact hy
  refine ⟨t, ht, MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance, ?_⟩
  rw [← Category.assoc, h.w, Category.assoc]
  exact hFlat

namespace MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens)
private abbrev R := Γ(X, U.val)

variable (S : Type) [CommRing S] [Algebra (R U) S] [Module.Flat (R U) S]

private abbrev J := (I.ideal U).map (algebraMap (R U) S)
private abbrev D := Module.Dual S (J I U S)
private abbrev a := Spec.map (CommRingCat.ofHom (algebraMap (R U) S)) ≫ U.property.fromSpec

/-- After an actual flat change of affine curve chart with a regular principal
marking ideal, the original projectivization is the unchanged local curve. -/
theorem actualIdealDualRelativeProj_regularPrincipalFlatChart_isIso (r : S)
    (h : J I U S = Ideal.span {r}) (hr : r ∈ nonZeroDivisorsRight S) :
    IsIso (pullback.snd (actualIdealDualRelativeProj_toBase I) (a U S)) := by
  let e : S ≃ₗ[S] J I U S :=
    (LinearEquiv.ofInjective (LinearMap.toSpanSingleton S S r)
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton_eq_bot_iff.mpr hr))).trans
        (LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton (R := S) (M := S) r).trans h.symm))
  let d : D I U S ≃ₗ[S] S :=
    (LinearEquiv.congrLeft S S e.symm).trans (LinearMap.ringLmapEquivSelf S S S)
  let hCart := actualIdealDualRelativeProj_affineFlatChange_isPullback I U S
  have hProj : IsIso (intrinsicSymmetricProj_toBase S (D I U S)) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne d
  have hComp : IsIso (hCart.isoPullback.hom ≫ pullback.snd (actualIdealDualRelativeProj_toBase I) (a U S)) := by
    rw [hCart.isoPullback_hom_snd]
    exact hProj
  exact IsIso.of_isIso_comp_left hCart.isoPullback.hom _

end MarkedCurves

end WP.AlgebraicGeometry
