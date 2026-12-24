import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalComparisonRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineReadoutPullbackAssociativity

/-! The actual tensor readout of an affine canonical frame composes
with the original affine chart refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualAffineTensorReadout_paste {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {L₀ L₁ L₂ : C} {X₀ X₁ X₂ X₃ X₄ : D}
    (c : X₀ ≅ X₁) (d : X₁ ≅ F.obj L₀) (a₁ : L₀ ≅ L₁) (b₁ : L₁ ≅ L₂)
    (a₂ : X₀ ≅ X₂) (e : X₂ ≅ F.obj L₁) (b₂ : F.obj L₂ ≅ X₃)
    (b₃ : X₃ ≅ X₄) (b₀ : X₂ ≅ X₄)
    (h₀ : c ≪≫ d ≪≫ F.mapIso a₁ = a₂ ≪≫ e)
    (h₁ : e ≪≫ F.mapIso b₁ ≪≫ b₂ ≪≫ b₃ = b₀) :
    c ≪≫ d ≪≫ F.mapIso (a₁ ≪≫ b₁) ≪≫ (b₂ ≪≫ b₃) = a₂ ≪≫ b₀ := by
  calc
    _ = (c ≪≫ d ≪≫ F.mapIso a₁) ≪≫ F.mapIso b₁ ≪≫ b₂ ≪≫ b₃ := by
      rw [F.mapIso_trans]
      simp only [Iso.trans_assoc]
    _ = (a₂ ≪≫ e) ≪≫ F.mapIso b₁ ≪≫ b₂ ≪≫ b₃ :=
      congrArg (fun a ↦ a ≪≫ F.mapIso b₁ ≪≫ b₂ ≪≫ b₃) h₀
    _ = a₂ ≪≫ (e ≪≫ F.mapIso b₁ ≪≫ b₂ ≪≫ b₃) := by simp only [Iso.trans_assoc]
    _ = _ := congrArg (a₂ ≪≫ ·) h₁

section Associated

variable {A T U : Type} [CommRing A] [CommRing T] [CommRing U]
  [Algebra A T] [Algebra A U] [Algebra T U] [IsScalarTower A T U]
  {X : Scheme.{0}} (g : Spec (CommRingCat.of A) ⟶ X) (M : X.Modules)
  (L : ModuleCat.{0} A)
  (e : (Scheme.Modules.pullback g).obj M ≅ tilde (R := CommRingCat.of A) L)

/-- The actual tensor readout on an affine pullback of an associated module. -/
def actualAffineTensorReadout
    {Z : Type} [CommRing Z] [Algebra A Z]
    (a : CommRingCat.of A ⟶ CommRingCat.of Z) (ha : a.hom = algebraMap A Z) :
    (Scheme.Modules.pullback (Spec.map a ≫ g)).obj M ≅
      tilde (R := CommRingCat.of Z) (ModuleCat.of Z (Z ⊗[A] L)) :=
  (((Scheme.Modules.pullbackComp (Spec.map a) g).app M).symm ≪≫
    (Scheme.Modules.pullback (Spec.map a)).mapIso e) ≪≫ affineTensorPullback a ha L

set_option maxRecDepth 2300 in
set_option maxHeartbeats 350000 in
-- Match the actual pullback comparisons before cancelling the coefficient tensors.
/-- Actual successive affine readouts use the direct tensor readout after cancellation. -/
theorem actualAffineTensorReadout_comp :
    let a₀ := CommRingCat.ofHom (algebraMap A T)
    let b₀ := CommRingCat.ofHom (algebraMap T U)
    let h₀ : Spec.map (a₀ ≫ b₀) = Spec.map b₀ ≫ Spec.map a₀ := Spec.map_comp a₀ b₀
    let h₁ : Spec.map (a₀ ≫ b₀) ≫ g = Spec.map b₀ ≫ Spec.map a₀ ≫ g :=
      (congrArg (fun f ↦ f ≫ g) h₀).trans (Category.assoc _ _ _)
    let r := actualAffineTensorReadout g M L e (Z := T) a₀ rfl
    let ρ := actualAffineTensorRefinementIso (T := T) (U := U) L
    let s := actualAffineTensorReadout g M L e (Z := U) (a₀ ≫ b₀) (IsScalarTower.algebraMap_eq A T U).symm
    (Scheme.Modules.pullbackCongr h₁).app M ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map b₀) (Spec.map a₀ ≫ g)).app M).symm ≪≫
      (Scheme.Modules.pullback (Spec.map b₀)).mapIso r ≪≫ ρ = s := by
  let a₀ := CommRingCat.ofHom (algebraMap A T)
  let b₀ := CommRingCat.ofHom (algebraMap T U)
  let x₀ := Spec.map a₀
  let y₀ := Spec.map b₀
  let z₀ := Spec.map (a₀ ≫ b₀)
  let Q := tilde (R := CommRingCat.of A) L
  let P := Scheme.Modules.pullback y₀
  let h₀ : z₀ = y₀ ≫ x₀ := Spec.map_comp a₀ b₀
  let h₁ : z₀ ≫ g = y₀ ≫ x₀ ≫ g := (congrArg (fun f ↦ f ≫ g) h₀).trans (Category.assoc _ _ _)
  let E := (Scheme.Modules.pullbackCongr h₁).app M
  let D := ((Scheme.Modules.pullbackComp y₀ (x₀ ≫ g)).app M).symm
  let J := (affinePullbackCompositeIso a₀ b₀).app Q
  let A₁ := ((Scheme.Modules.pullbackComp x₀ g).app M).symm ≪≫
    (Scheme.Modules.pullback x₀).mapIso e
  let A₂ := ((Scheme.Modules.pullbackComp z₀ g).app M).symm ≪≫
    (Scheme.Modules.pullback z₀).mapIso e
  let B₁ := affineTensorPullback (A := A) (T := T) a₀ rfl L
  let B₂ := affineTensorPullback (A := T) (T := U) b₀ rfl (ModuleCat.of T (T ⊗[A] L))
  let B₃ := (tilde.functor (CommRingCat.of U)).mapIso
    (AlgebraTensorModule.cancelBaseChange A T U U L).toModuleIso
  let B₀ := affineTensorPullback (A := A) (T := U) (a₀ ≫ b₀) (IsScalarTower.algebraMap_eq A T U).symm L
  have hE : E ≪≫ D ≪≫ P.mapIso A₁ = A₂ ≪≫ J := by
    have h := actualAffineReadout_pullback_assoc y₀ x₀ g h₀ e
    change E ≪≫ D ≪≫ P.mapIso A₁ =
      ((Scheme.Modules.pullbackComp z₀ g).app M).symm ≪≫
      (Scheme.Modules.pullback z₀).mapIso e ≪≫ (Scheme.Modules.pullbackCongr h₀).app Q ≪≫
      ((Scheme.Modules.pullbackComp y₀ x₀).app Q).symm at h
    have hJ : (Scheme.Modules.pullbackCongr h₀).app Q ≪≫
        ((Scheme.Modules.pullbackComp y₀ x₀).app Q).symm = J := by
      dsimp only [J, affinePullbackCompositeIso]
      rw [NatIso.trans_app]
      rfl
    calc
      _ = ((Scheme.Modules.pullbackComp z₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback z₀).mapIso e ≪≫ (Scheme.Modules.pullbackCongr h₀).app Q ≪≫
          ((Scheme.Modules.pullbackComp y₀ x₀).app Q).symm := h
      _ = A₂ ≪≫ ((Scheme.Modules.pullbackCongr h₀).app Q ≪≫
          ((Scheme.Modules.pullbackComp y₀ x₀).app Q).symm) := by simp only [A₂, Iso.trans_assoc]
      _ = A₂ ≪≫ J := congrArg (A₂ ≪≫ ·) hJ
  have hT : J ≪≫ P.mapIso B₁ ≪≫ B₂ ≪≫ B₃ = B₀ :=
    affineTensorPullback_comp (A := A) (T := T) (U := U) L
  change E ≪≫ D ≪≫ P.mapIso (A₁ ≪≫ B₁) ≪≫ (B₂ ≪≫ B₃) = A₂ ≪≫ B₀
  exact actualAffineTensorReadout_paste P E D A₁ B₁ A₂ J B₂ B₃ B₀ hE hT

private theorem actualAffineReadout_congr_symm {V W : Scheme.{0}} {f g : V ⟶ W}
    (h : f = g) (M : W.Modules) :
    (Scheme.Modules.pullbackCongr h.symm).app M = ((Scheme.Modules.pullbackCongr h).app M).symm := by
  subst g
  rfl

set_option maxRecDepth 2100 in
set_option maxHeartbeats 1850000 in
-- Transport the actual affine tensor readout along the supplied equality of original scheme maps.
/-- The literal affine tensor readout on a specified affine source
commutes with further scalar extension and the actual tensor cancellation. -/
theorem actualAffineTensorReadout_refine (k : Spec (CommRingCat.of T) ⟶ X)
    (h : k = Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ g) :
    let a₀ := CommRingCat.ofHom (algebraMap A T)
    let b₀ := CommRingCat.ofHom (algebraMap T U)
    let l := Spec.map b₀
    let h₀ : Spec.map (a₀ ≫ b₀) ≫ g = l ≫ Spec.map a₀ ≫ g :=
      (congrArg (fun f ↦ f ≫ g) (Spec.map_comp a₀ b₀)).trans (Category.assoc _ _ _)
    let h₁ : l ≫ k = Spec.map (a₀ ≫ b₀) ≫ g :=
      (congrArg (fun f ↦ l ≫ f) h).trans h₀.symm
    ((Scheme.Modules.pullbackComp l k).app M).symm ≪≫
      (Scheme.Modules.pullback l).mapIso ((Scheme.Modules.pullbackCongr h).app M ≪≫
        actualAffineTensorReadout g M L e (Z := T) a₀ rfl) ≪≫
      actualAffineTensorRefinementIso (T := T) (U := U) L =
    (Scheme.Modules.pullbackCongr h₁).app M ≪≫
      actualAffineTensorReadout g M L e (Z := U) (a₀ ≫ b₀)
        (IsScalarTower.algebraMap_eq A T U).symm := by
  subst k
  let a₀ := CommRingCat.ofHom (algebraMap A T)
  let b₀ := CommRingCat.ofHom (algebraMap T U)
  let l := Spec.map b₀
  let v := Spec.map a₀ ≫ g
  let h₀ : Spec.map (a₀ ≫ b₀) ≫ g = l ≫ v :=
    (congrArg (fun f ↦ f ≫ g) (Spec.map_comp a₀ b₀)).trans (Category.assoc _ _ _)
  let C := Scheme.Modules.pullbackCongr h₀
  let P := Scheme.Modules.pullback l
  let r := actualAffineTensorReadout g M L e (Z := T) a₀ rfl
  let s := actualAffineTensorRefinementIso (T := T) (U := U) L
  let D := ((Scheme.Modules.pullbackComp l v).app M).symm
  let B := actualAffineTensorReadout g M L e (Z := U) (a₀ ≫ b₀) (IsScalarTower.algebraMap_eq A T U).symm
  have hComp : C.app M ≪≫ D ≪≫ P.mapIso r ≪≫ s = B :=
    actualAffineTensorReadout_comp (T := T) (U := U) g M L e
  change D ≪≫ P.mapIso (Iso.refl _ ≪≫ r) ≪≫ s =
    (Scheme.Modules.pullbackCongr h₀.symm).app M ≪≫ B
  rw [Iso.refl_trans, actualAffineReadout_congr_symm h₀, ← hComp]
  change D ≪≫ P.mapIso r ≪≫ s = (C.app M).symm ≪≫ C.app M ≪≫ D ≪≫ P.mapIso r ≪≫ s
  exact (Iso.symm_self_id_assoc (C.app M) (D ≪≫ P.mapIso r ≪≫ s)).symm

end Associated

end WP.AlgebraicGeometry.MarkedCurves
