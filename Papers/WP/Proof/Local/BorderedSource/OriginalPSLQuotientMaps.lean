import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Equivariant homeomorphisms and homeomorphisms of the original
complete PSL quotients are related by the literal universal covers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)

variable (S T : SurfaceGroup)

/-- Lift a homeomorphism of two actual complete quotients to their common
upper half-plane and recover the original PSL deck equivalence. -/
theorem exists_original_PSL_quotient_homeomorph_lift (h : OrbitSurface S ≃ₜ OrbitSurface T) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Deck S ≃* Deck T),
      (∀ z, projection T (F z) = h (projection S z)) ∧
      ∀ (a : Deck S) z, F ((a : PSL2) • z) = (e a : PSL2) • F z := by
  let l := classicalLift (Deck S) S.property.2
  let r := classicalLift (Deck T) T.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck S) S.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck S) S.property.2
  let : DiscreteTopology r.group := classicalLift_discrete (Deck T) T.property.2
  let : IsCancelSMul r.group ℍ := classicalLift_free (Deck T) T.property.2
  let E := liftHomeomorph S l
  let D := liftHomeomorph T r
  let H := E.trans (h.trans D.symm)
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let π' := WP.Geometry.HyperbolicModel.OrbitSurface.projection r.group
  obtain ⟨y,hy⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective r.group
    (H (π UpperHalfPlane.I))
  obtain ⟨F,A,_,hF,hA⟩ :=
    original_SL_quotients_homeomorph_lift l.group r.group H UpperHalfPlane.I y hy
  let e := l.equivalence.symm.trans (A.trans r.equivalence)
  refine ⟨F,e,?_,?_⟩
  · intro z
    have hz := congrArg D (hF z)
    change projection T (F z) = D (D.symm (h (projection S z))) at hz
    rwa [D.apply_symm_apply] at hz
  · intro a z
    let a' := l.equivalence.symm a
    have hSrc : (a : PSL2) • z = (a' : SL(2,ℝ)) • z := by
      simpa only [a',MulEquiv.apply_symm_apply] using lift_action S l a' z
    change F ((a : PSL2) • z) = (r.equivalence (A a') : PSL2) • F z
    rw [hSrc,lift_action T r]
    exact hA a' z

private def descendOriginalPSLHomeomorph (F : ℍ ≃ₜ ℍ) (e : Deck S ≃* Deck T)
    (h : ∀ (a : Deck S) z, F ((a : PSL2) • z) = (e a : PSL2) • F z) :
    C(OrbitSurface S,OrbitSurface T) := by
  let f : OrbitSurface S → OrbitSurface T :=
    Quotient.lift (projection T ∘ F) (fun x y he => by
      have hxy : projection S x = projection S y := Quotient.sound he
      obtain ⟨a,ha⟩ := (projection_eq_iff S x y).mp hxy
      change projection T (F x) = projection T (F y)
      rw [←ha,show F (a • x) = e a • F x from h a x,projection_smul])
  have hf : Continuous f :=
    (isOpenQuotientMap_projection S).isQuotientMap.continuous_iff.mpr
      ((continuous_projection T).comp F.continuous)
  exact ⟨f,hf⟩

/-- An equivariant homeomorphism of the actual upper half-plane descends
to the original complete PSL quotients. -/
theorem exists_original_PSL_quotient_homeomorph_of_equivariant (F : ℍ ≃ₜ ℍ)
    (e : Deck S ≃* Deck T)
    (h : ∀ (a : Deck S) z, F ((a : PSL2) • z) = (e a : PSL2) • F z) :
    ∃ H : OrbitSurface S ≃ₜ OrbitSurface T, ∀ z, H (projection S z) = projection T (F z) := by
  have hInv (a : Deck T) (z : ℍ) :
      F.symm ((a : PSL2) • z) = (e.symm a : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,h,e.apply_symm_apply,F.apply_symm_apply]
  let f := descendOriginalPSLHomeomorph S T F e h
  let g := descendOriginalPSLHomeomorph T S F.symm e.symm hInv
  let H : OrbitSurface S ≃ₜ OrbitSurface T := {
    toFun := f
    invFun := g
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
    left_inv := fun x => by
      obtain ⟨z,rfl⟩ := projection_surjective S x
      change projection S (F.symm (F z)) = projection S z
      rw [F.symm_apply_apply]
    right_inv := fun x => by
      obtain ⟨z,rfl⟩ := projection_surjective T x
      change projection T (F (F.symm z)) = projection T z
      rw [F.apply_symm_apply] }
  exact ⟨H,fun _ => rfl⟩

end WP.V5.Local.BorderedSource
