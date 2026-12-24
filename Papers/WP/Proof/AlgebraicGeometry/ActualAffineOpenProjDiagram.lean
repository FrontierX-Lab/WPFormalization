import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleScalarComparison
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestrictionPullback

/-! The actual projective schemes of a quasi-coherent module's sections form
the original affine open restriction diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped TensorProduct ChangeOfRings

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent]

private abbrev J := X.affineOpens
private abbrev U (i : J (X := X)) : X.Opens := i.val
private abbrev A (i : J (X := X)) := Γ(X, U i)
private abbrev N (i : J (X := X)) := Γ(M, U i)

private theorem affineOpenModuleRestriction_span {i j : J (X := X)} (h : i ≤ j) :
    Submodule.span (A i) (Set.range (openModuleRestriction M h)) = ⊤ := by
  let f := openCoefficientRestriction h
  let : Algebra (A j) (A i) := f.toAlgebra
  let e : A i ⊗[A j] N M j ≃ₗ[A i] N M i :=
    (affineOpenModuleScalarComparison M j.property i.property h).toLinearEquiv
  let W := Submodule.span (A i) (Set.range (openModuleRestriction M h))
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := e.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul r m =>
    have he : e ((1 : A i) ⊗ₜ[A j] m) = openModuleRestriction M h m :=
      affineOpenModuleScalarComparison_one_tmul M j.property i.property h m
    change e (r ⊗ₜ[A j] m) ∈ W
    have hr : r ⊗ₜ[A j] m = r • ((1 : A i) ⊗ₜ[A j] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hr, LinearEquiv.map_smul, he]
    exact W.smul_mem r (Submodule.subset_span ⟨m, rfl⟩)
  | add y z hy hz =>
    rw [map_add]
    exact W.add_mem hy hz

private def localProjRestriction {i j : J (X := X)} (h : i ≤ j) :
    intrinsicSymmetricProj (A i) (N M i) ⟶ intrinsicSymmetricProj (A j) (N M j) :=
  intrinsicSymmetricProjRestriction (openCoefficientRestriction h) (openModuleRestriction M h)
    (affineOpenModuleRestriction_span M h)

private theorem projRestriction_eq {R S P Q : Type} [CommRing R] [CommRing S]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module S Q]
    {f g : R →+* S} {l : P →ₛₗ[f] Q} {k : P →ₛₗ[g] Q}
    (hl : Submodule.span S (Set.range l) = ⊤) (hk : Submodule.span S (Set.range k) = ⊤)
    (h : f = g) (he : ∀ m, l m = k m) :
    intrinsicSymmetricProjRestriction f l hl = intrinsicSymmetricProjRestriction g k hk := by
  subst g
  obtain rfl : l = k := LinearMap.ext he
  rfl

/-- The diagram of actual projectivizations of a quasi-coherent module on all original affine opens. -/
def actualAffineOpenProjDiagram : J (X := X) ⥤ Scheme where
  obj i := intrinsicSymmetricProj (A i) (N M i)
  map f := localProjRestriction M (leOfHom f)
  map_id i := by
    let l : N M i →ₗ[A i] N M i := LinearMap.id
    have hSpan : Submodule.span (A i) (Set.range l) = ⊤ := by
      rw [show Set.range l = Set.univ from Set.range_eq_univ.mpr Function.surjective_id,
        Submodule.span_univ]
    exact (projRestriction_eq _ hSpan openCoefficientRestriction_refl
      (openModuleRestriction_refl M)).trans (intrinsicSymmetricProjRestriction_id hSpan)
  map_comp {i j k} f g := by
    let l := openModuleRestriction M (leOfHom f)
    let r := openModuleRestriction M (leOfHom g)
    have he : openCoefficientRestriction (leOfHom (f ≫ g)) =
        (openCoefficientRestriction (leOfHom f)).comp (openCoefficientRestriction (leOfHom g)) :=
      openCoefficientRestriction_trans (leOfHom g) (leOfHom f)
    let : RingHomCompTriple (openCoefficientRestriction (leOfHom g)) (openCoefficientRestriction (leOfHom f))
        ((openCoefficientRestriction (leOfHom f)).comp (openCoefficientRestriction (leOfHom g))) := ⟨rfl⟩
    let lk : _ →ₛₗ[(openCoefficientRestriction (leOfHom f)).comp
        (openCoefficientRestriction (leOfHom g))] _ := l.comp r
    have hSpan : Submodule.span (A i) (Set.range lk) = ⊤ := by
      rw [show Set.range lk = Set.range (openModuleRestriction M (leOfHom (f ≫ g))) from
        congrArg (Set.range : (N M k → N M i) → Set (N M i))
          (funext (fun x => (openModuleRestriction_trans M (leOfHom g) (leOfHom f) x).symm))]
      exact affineOpenModuleRestriction_span M (leOfHom (f ≫ g))
    exact (projRestriction_eq _ hSpan he (openModuleRestriction_trans M (leOfHom g) (leOfHom f))).trans
      (intrinsicSymmetricProjRestriction_comp _ _ r l _ _ hSpan).symm

private abbrev projToAffineOpen (i : J (X := X)) := intrinsicSymmetricProj_toBase (A i) (N M i)

/-- The original projection to the base restricts compatibly on every actual affine chart. -/
def actualAffineOpenProjDiagramProjection :
    actualAffineOpenProjDiagram M ⟶ (Functor.const (J (X := X))).obj X where
  app i := projToAffineOpen M i ≫ i.property.fromSpec
  naturality {i j} f := by
    change localProjRestriction M (leOfHom f) ≫ projToAffineOpen M j ≫ j.property.fromSpec =
      (projToAffineOpen M i ≫ i.property.fromSpec) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc]
    rw [localProjRestriction, intrinsicSymmetricProjRestriction_over, Category.assoc]
    exact congrArg (projToAffineOpen M i ≫ ·) (j.property.map_fromSpec i.property (homOfLE (leOfHom f)).op)

/-- The transition for each inclusion of original affine opens is the actual Cartesian restriction. -/
theorem actualAffineOpenProjDiagram_cartesian {i j : J (X := X)} (f : i ⟶ j) :
    IsPullback ((actualAffineOpenProjDiagram M).map f) (projToAffineOpen M i) (projToAffineOpen M j)
      (Spec.map (X.presheaf.map (homOfLE (leOfHom f)).op)) := by
  let h := leOfHom f
  let : Algebra (A j) (A i) := (openCoefficientRestriction h).toAlgebra
  let e : A i ⊗[A j] N M j ≃ₗ[A i] N M i :=
    (affineOpenModuleScalarComparison M j.property i.property h).toLinearEquiv
  exact intrinsicSymmetricProjRestriction_isPullback (openModuleRestriction M h)
    (affineOpenModuleRestriction_span M h) e (affineOpenModuleScalarComparison_one_tmul M j.property i.property h)

end WP.AlgebraicGeometry.MarkedCurves
