import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero

/-! Field extension of the actual affine structure module sheaf sections,
including restrictions and finite products. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.CurveGenus

open WP.Geometry

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {X Y : Scheme.{u}}

/-- Ground constants evaluated on the actual given open. -/
def openGroundConstants {E : Type u} [Field E] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of E)) (V : Z.Opens) : CommRingCat.of E ⟶ Γ(Z, V) :=
  affineGroundConstants q V

variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

include H in
/-- Actual section rings on affine opens are related by the ground-field pushout. -/
theorem affine_open_sections_field_change_isPushout (V : X.Opens) (hV : IsAffineOpen V) :
    IsPushout (openGroundConstants q V) (CommRingCat.ofHom (algebraMap K L))
      (g.app V) (openGroundConstants p (g ⁻¹ᵁ V)) :=
  affine_open_sections_scalar_change_isPushout H V hV

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable (V : X.Opens) (hV : IsAffineOpen V)

/-- On the preimage of an actual affine open, sections are the scalar extension of its sections. -/
def affineOpenSectionTensorEquiv :
    letI : Algebra K Γ(X, V) := (openGroundConstants q V).hom.toAlgebra
    letI : Algebra L Γ(Y, g ⁻¹ᵁ V) := (openGroundConstants p (g ⁻¹ᵁ V)).hom.toAlgebra
    (L ⊗[K] Γ(X, V)) ≃ₐ[L] Γ(Y, g ⁻¹ᵁ V) :=
  affineSectionTensorEquiv H V hV

theorem affineOpenSectionTensorEquiv_tmul (a : L) (b : Γ(X, V)) :
    letI : Algebra K Γ(X, V) := (openGroundConstants q V).hom.toAlgebra
    affineOpenSectionTensorEquiv H V hV (a ⊗ₜ[K] b) =
      openGroundConstants p (g ⁻¹ᵁ V) a * g.app V b :=
  affineSectionTensorEquiv_tmul H V hV a b

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}

@[reassoc]
theorem openGroundConstants_restrict {E : Type u} [Field E] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of E)) {V W : Z.Opens} (h : W ≤ V) :
    openGroundConstants p V ≫ Z.presheaf.map (homOfLE h).op = openGroundConstants p W :=
  affineGroundConstants_restrict p h

/-- The actual restriction of sections as an algebra map for the original ground field. -/
def openGroundRestriction {E : Type u} [Field E] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of E)) {V W : Z.Opens} (h : W ≤ V) :
    letI : Algebra E Γ(Z, V) := (openGroundConstants p V).hom.toAlgebra
    letI : Algebra E Γ(Z, W) := (openGroundConstants p W).hom.toAlgebra
    Γ(Z, V) →ₐ[E] Γ(Z, W) :=
  affineGroundRestriction p h

variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

/-- Exact scalar extension of actual affine sections intertwines the original restrictions. -/
theorem affineOpenSectionTensorEquiv_naturality {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) :
    let : Algebra K Γ(X, V) := (openGroundConstants q V).hom.toAlgebra
    let : Algebra K Γ(X, W) := (openGroundConstants q W).hom.toAlgebra
    ∀ z : L ⊗[K] Γ(X, V),
      openGroundRestriction p ((Opens.map g.base).monotone h)
        (affineOpenSectionTensorEquiv H V hV z) =
        affineOpenSectionTensorEquiv H W hW
          ((Algebra.TensorProduct.map (AlgHom.id K L) (openGroundRestriction q h)) z) :=
  affineSectionTensorEquiv_naturality H hV hW h

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open WP.Geometry ProjectiveH1

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

abbrev groundStructureModuleSheaf {E : Type u} [Field E] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (CommRingCat.of E)) := structureModuleSheaf Z (GroundSections.constants s).hom

/-- Tensor comparison on the actual native structure module sheaf sections. -/
def fieldPullbackStructureSectionTensor (V : X.Opens) (hV : IsAffineOpen V) :
    (L ⊗[K] ((groundStructureModuleSheaf q).obj.obj (op V))) ≃ₗ[L]
      (groundStructureModuleSheaf p).obj.obj (op (g ⁻¹ᵁ V)) :=
  affinePullbackStructureSectionTensor H V hV

/-- The same comparison commutes with the actual structure module sheaf restriction maps. -/
theorem fieldPullbackStructureSectionTensor_naturality {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    (z : L ⊗[K] ((groundStructureModuleSheaf q).obj.obj (op V))) :
    ((groundStructureModuleSheaf p).obj.map ((Opens.map g.base).map (homOfLE h)).op).hom
      (fieldPullbackStructureSectionTensor H V hV z) =
      fieldPullbackStructureSectionTensor H W hW
        (AlgebraTensorModule.lTensor L L
          ((groundStructureModuleSheaf q).obj.map (homOfLE h).op).hom z) :=
  affinePullbackStructureSectionTensor_naturality H hV hW h z

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u v
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i))

/-- Scalar extension commutes with the finite product of actual affine section modules. -/
def fieldPullbackFiniteSectionProduct :
    (L ⊗[K] (∀ i, (groundStructureModuleSheaf q).obj.obj (op (V i)))) ≃ₗ[L]
      (∀ i, (groundStructureModuleSheaf p).obj.obj (op (g ⁻¹ᵁ V i))) :=
  affinePullbackFiniteSectionProduct H V hV

@[simp]
theorem fieldPullbackFiniteSectionProduct_tmul
    (a : L) (s : ∀ i, (groundStructureModuleSheaf q).obj.obj (op (V i))) (i : ι) :
    fieldPullbackFiniteSectionProduct H V hV (a ⊗ₜ[K] s) i =
      fieldPullbackStructureSectionTensor H (V i) (hV i) (a ⊗ₜ[K] s i) := rfl

end WP.AlgebraicGeometry.CurveGenus
