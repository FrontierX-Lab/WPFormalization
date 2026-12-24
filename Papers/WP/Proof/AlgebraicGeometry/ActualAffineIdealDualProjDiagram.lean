import Papers.WP.Proof.AlgebraicGeometry.ActualAffineIdealDualProj
import Papers.WP.Proof.AlgebraicGeometry.AffineIdealSheafDualNaturality

/-! The actual affine Proj charts of the defining ideal's dual glue via their genuine canonical restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] (I : X.IdealSheafData)

private theorem projectiveModuleRestriction_congr {R S P Q : Type} [CommRing R] [CommRing S]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module S Q]
    {f g : R →+* S} {l : P →ₛₗ[f] Q} {k : P →ₛₗ[g] Q}
    (hl : Submodule.span S (Set.range l) = ⊤) (hk : Submodule.span S (Set.range k) = ⊤)
    (h : f = g) (he : ∀ m, l m = k m) :
    intrinsicSymmetricProjRestriction f l hl = intrinsicSymmetricProjRestriction g k hk := by
  subst g
  obtain rfl : l = k := LinearMap.ext he
  rfl

private abbrev A (U : X.affineOpens) := Γ(X, U)
private abbrev D (U : X.affineOpens) := Module.Dual (A U) (I.ideal U)

/-- The canonical actual affine diagram of the dual of the original defining ideal. -/
def actualAffineIdealDualProjDiagram : X.affineOpens ⥤ Scheme where
  obj U := actualAffineIdealDualProj I U
  map f := actualAffineIdealDualProj_restriction I (leOfHom f)
  map_id U := by
    let : Fact (U ≤ U) := ⟨le_rfl⟩
    let l : D I U →ₗ[A U] D I U := LinearMap.id
    have hSpan : Submodule.span (A U) (Set.range l) = ⊤ := by
      rw [show Set.range l = Set.univ from Set.range_eq_univ.mpr Function.surjective_id,
        Submodule.span_univ]
    exact (projectiveModuleRestriction_congr _ hSpan openCoefficientRestriction_refl
      (affineIdealSheafDualRestriction_refl I U)).trans (intrinsicSymmetricProjRestriction_id hSpan)
  map_comp {U V W} f g := by
    let h₁ : U ≤ V := leOfHom f
    let h₂ : V ≤ W := leOfHom g
    let : Fact (U ≤ V) := ⟨h₁⟩
    let : Fact (V ≤ W) := ⟨h₂⟩
    let : Fact (U ≤ W) := ⟨h₁.trans h₂⟩
    let f₁ : A W →+* A V := openCoefficientRestriction h₂
    let f₂ : A V →+* A U := openCoefficientRestriction h₁
    let f₃ : A W →+* A U := openCoefficientRestriction (h₁.trans h₂)
    let r : D I W →ₛₗ[f₁] D I V := affineIdealSheafDualRestriction (U := W) (V := V) I
    let l : D I V →ₛₗ[f₂] D I U := affineIdealSheafDualRestriction (U := V) (V := U) I
    let s : D I W →ₛₗ[f₃] D I U := affineIdealSheafDualRestriction (U := W) (V := U) I
    let : RingHomCompTriple f₁ f₂ (f₂.comp f₁) := ⟨rfl⟩
    let lr : D I W →ₛₗ[f₂.comp f₁] D I U := l.comp r
    have hEq : f₃ = f₂.comp f₁ := openCoefficientRestriction_trans h₂ h₁
    have hs (m : D I W) : s m = lr m := affineIdealSheafDualRestriction_trans I W V U m
    have hSpan : Submodule.span (A U) (Set.range lr) = ⊤ := by
      rw [show Set.range lr = Set.range s from
        congrArg (Set.range : (D I W → D I U) → Set (D I U)) (funext (fun m => (hs m).symm))]
      exact affineIdealDualRestriction_span I (h₁.trans h₂)
    exact (projectiveModuleRestriction_congr _ hSpan hEq hs).trans
      (intrinsicSymmetricProjRestriction_comp f₁ f₂ r l _ _ hSpan).symm

/-- The genuine original coefficient maps on the dual Proj diagrams agree on the base scheme. -/
def actualAffineIdealDualProjDiagramProjection :
    actualAffineIdealDualProjDiagram I ⟶ (Functor.const X.affineOpens).obj X where
  app U := actualAffineIdealDualProj_toBase I U ≫ U.property.fromSpec
  naturality {V U} f := by
    change actualAffineIdealDualProj_restriction I (leOfHom f) ≫
      actualAffineIdealDualProj_toBase I U ≫ U.property.fromSpec =
      (actualAffineIdealDualProj_toBase I V ≫ V.property.fromSpec) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, actualAffineIdealDualProj_restriction,
      intrinsicSymmetricProjRestriction_over, Category.assoc]
    exact congrArg (actualAffineIdealDualProj_toBase I V ≫ ·)
      (U.property.map_fromSpec V.property (homOfLE (show V.val ≤ U.val from leOfHom f)).op)

end WP.AlgebraicGeometry.MarkedCurves
