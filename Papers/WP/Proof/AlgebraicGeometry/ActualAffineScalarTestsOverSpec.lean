import Papers.WP.Proof.AlgebraicGeometry.ActualSpecAlgebraPointsNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTestSchemeSheafComparison

/-! Literal affine scalar algebras give a fully faithful Zariski testing subsite over Spec R. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace WP.AlgebraicGeometry

variable (R : Type u) [CommRing R]

private abbrev Base := Spec (CommRingCat.of R)

/-- A commutative scalar algebra gives the actual affine test scheme over the fixed base. -/
def actualAffineScalarTests : (CommAlgCat.{u} R)ᵒᵖ ⥤ Over (Base R) where
  obj A := Over.mk (Spec.algebraMap R A.unop)
  map {A B} f := Over.homMk (Spec.map (CommRingCat.ofHom f.unop.hom.toRingHom))
    (actualSpecMap_algHom_over f.unop.hom)
  map_id A := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id A.unop)) = 𝟙 _
    simp
  map_comp f g := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (f.unop.hom.toRingHom.comp g.unop.hom.toRingHom)) =
      Spec.map (CommRingCat.ofHom f.unop.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom g.unop.hom.toRingHom)
    rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- An original map between two affine scalar schemes comes from its original scalar algebra map. -/
instance actualAffineScalarTests_full : (actualAffineScalarTests R).Full where
  map_surjective {A B} f := by
    let p : {p : Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of B.unop) //
      p ≫ Spec.algebraMap R B.unop = Spec.algebraMap R A.unop} := ⟨f.left, Over.w f⟩
    let g := Spec.homEquivAlgHom p
    refine ⟨(CommAlgCat.ofHom g).op, ?_⟩
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom g.toRingHom) = f.left
    exact Spec.map_preimage f.left

/-- The underlying original scheme map determines the affine scalar algebra homomorphism. -/
instance actualAffineScalarTests_faithful : (actualAffineScalarTests R).Faithful where
  map_injective {A B} {f g} h := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have hs : Spec.map (CommRingCat.ofHom f.unop.hom.toRingHom) =
        Spec.map (CommRingCat.ofHom g.unop.hom.toRingHom) := congrArg (fun k => k.left) h
    exact congrArg (fun k => k x) (Spec.map_injective hs)

/-- The genuine affine open cover of every test scheme is a cover by actual algebras over R. -/
instance actualAffineScalarTests_isCoverDense :
    (actualAffineScalarTests R).IsCoverDense (Scheme.zariskiTopology.over (Base R)) where
  is_cover T := by
    let U := T.left.affineOpenCover
    let V (i : U.I₀) : Over (Base R) := Over.mk (U.f i ≫ T.hom)
    let v (i : U.I₀) : V i ⟶ T := Over.homMk (U.f i)
    have hcover : Sieve.ofArrows V v ∈ (Scheme.zariskiTopology.over (Base R)) T := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact U.openCover.mem_grothendieckTopology
    refine (Scheme.zariskiTopology.over (Base R)).superset_covering ?_ hcover
    intro W f hf
    obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hf
    let C := U.X i
    let p := U.f i ≫ T.hom
    let : Algebra R C := (Spec.preimage p).hom.toAlgebra
    have hp : Spec.algebraMap R C = p := Spec.map_preimage p
    let A : (CommAlgCat.{u} R)ᵒᵖ := op (CommAlgCat.of R C)
    let e : V i ⟶ (actualAffineScalarTests R).obj A :=
      Over.homMk (𝟙 _) (by
        change 𝟙 (Spec C) ≫ Spec.algebraMap R C = p
        exact (Category.id_comp _).trans hp)
    let d : (actualAffineScalarTests R).obj A ⟶ T := Over.homMk (U.f i) hp.symm
    refine ⟨⟨A, g ≫ e, d, ?_⟩⟩
    apply Over.OverMorphism.ext
    change (g.left ≫ 𝟙 _) ≫ U.f i = g.left ≫ U.f i
    rw [Category.comp_id]

/-- An affine scalar point comparison promotes to representation on every scheme over Spec R. -/
def actualSchemeSliceRepresentable_of_scalarTests (X : Over (Base R))
    (F : Sheaf (Scheme.zariskiTopology.over (Base R)) (Type u))
    (e : (actualAffineScalarTests R).op ⋙ yoneda.obj X ≅
      (actualAffineScalarTests R).op ⋙ F.obj) : F.obj.RepresentableBy X := by
  let Y := (Scheme.zariskiTopology.over (Base R)).yoneda.obj X
  have e' : (actualAffineScalarTests R).op ⋙ Y.obj ≅
      (actualAffineScalarTests R).op ⋙ F.obj := e
  exact Functor.representableByEquiv.symm (Functor.IsCoverDense.presheafIso e')

end WP.AlgebraicGeometry
