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
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
variable {X Y : Scheme.{u}}

/-- Ground constants evaluated on the actual given open. -/
def affineGroundConstants {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of E)) (V : Z.Opens) : CommRingCat.of E ⟶ Γ(Z, V) :=
  (Scheme.ΓSpecIso (CommRingCat.of E)).inv ≫ q.appLE ⊤ V (by simp)

/-- Ground constants on the actual global sections over an affine ring. -/
def affineGroundConstantsTop {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of E)) : CommRingCat.of E ⟶ Γ(Z, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of E)).inv ≫ q.appTop

variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

include H in
/-- Actual section rings on affine opens are related by the affine coefficient pushout. -/
theorem affine_open_sections_scalar_change_isPushout (V : X.Opens) (hV : IsAffineOpen V) :
    IsPushout (affineGroundConstants q V) (CommRingCat.ofHom (algebraMap K L))
      (g.app V) (affineGroundConstants p (g ⁻¹ᵁ V)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hT : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ f ⁻¹ᵁ ⊤ := by simp [f]
  have hX : V ≤ q ⁻¹ᵁ ⊤ := by simp
  have hY : g ⁻¹ᵁ V = g ⁻¹ᵁ V ⊓ p ⁻¹ᵁ ⊤ := by simp
  have := isIso_pushoutSection_of_isAffineOpen H hT hX hY
    (isAffineOpen_top _) (isAffineOpen_top _) hV
  have h := (isIso_pushoutSection_iff H hT hX hY).mp inferInstance
  refine h.of_iso (Scheme.ΓSpecIso (CommRingCat.of K)) (Iso.refl _)
    (Scheme.ΓSpecIso (CommRingCat.of L)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [affineGroundConstants]
  · have ha : f.appLE (⊤ : (Spec (CommRingCat.of K)).Opens)
        (⊤ : (Spec (CommRingCat.of L)).Opens) hT = f.appTop := f.appLE_eq_app
    calc
      _ = f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom := congrArg (· ≫ _) ha
      _ = _ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L))
  · rw [← g.app_eq_appLE]
    simp
  · simp [affineGroundConstants]

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable (V : X.Opens) (hV : IsAffineOpen V)

/-- On the preimage of an actual affine open, sections are the scalar extension of its sections. -/
def affineSectionTensorEquiv :
    letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    letI : Algebra L Γ(Y, g ⁻¹ᵁ V) := (affineGroundConstants p (g ⁻¹ᵁ V)).hom.toAlgebra
    (L ⊗[K] Γ(X, V)) ≃ₐ[L] Γ(Y, g ⁻¹ᵁ V) := by
  letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  letI : Algebra L Γ(Y, g ⁻¹ᵁ V) := (affineGroundConstants p (g ⁻¹ᵁ V)).hom.toAlgebra
  let T := CommRingCat.isPushout_tensorProduct K L Γ(X, V)
  let C := (affine_open_sections_scalar_change_isPushout H V hV).flip
  let e := T.isoIsPushout _ _ C
  refine { __ := e.commRingCatIsoToRingEquiv, commutes' := ?_ }
  intro a
  change e.hom (a ⊗ₜ[K] 1) = affineGroundConstants p (g ⁻¹ᵁ V) a
  exact congrArg (fun m : CommRingCat.of L ⟶ Γ(Y, g ⁻¹ᵁ V) => m a) (T.inl_isoIsPushout_hom _ _ C)

theorem affineSectionTensorEquiv_tmul (a : L) (b : Γ(X, V)) :
    letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    affineSectionTensorEquiv H V hV (a ⊗ₜ[K] b) =
      affineGroundConstants p (g ⁻¹ᵁ V) a * g.app V b := by
  let : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let T := CommRingCat.isPushout_tensorProduct K L Γ(X, V)
  let C := (affine_open_sections_scalar_change_isPushout H V hV).flip
  let e := T.isoIsPushout _ _ C
  have ha : e.hom (a ⊗ₜ[K] 1) = affineGroundConstants p (g ⁻¹ᵁ V) a :=
    congrArg (fun m : CommRingCat.of L ⟶ Γ(Y, g ⁻¹ᵁ V) => m a) (T.inl_isoIsPushout_hom _ _ C)
  have hb : e.hom (1 ⊗ₜ[K] b) = g.app V b :=
    congrArg (fun m : Γ(X, V) ⟶ Γ(Y, g ⁻¹ᵁ V) => m b) (T.inr_isoIsPushout_hom _ _ C)
  change e.hom (a ⊗ₜ[K] b) = _
  calc
    _ = e.hom ((a ⊗ₜ[K] 1) * (1 ⊗ₜ[K] b)) := by simp [Algebra.TensorProduct.tmul_mul_tmul]
    _ = _ := by rw [map_mul, ha, hb]

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}

@[reassoc]
theorem affineGroundConstants_restrict {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of E)) {V W : Z.Opens} (h : W ≤ V) :
    affineGroundConstants p V ≫ Z.presheaf.map (homOfLE h).op = affineGroundConstants p W := by
  simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_map]

/-- The actual restriction of sections as an algebra map for the original ground field. -/
def affineGroundRestriction {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (CommRingCat.of E)) {V W : Z.Opens} (h : W ≤ V) :
    letI : Algebra E Γ(Z, V) := (affineGroundConstants p V).hom.toAlgebra
    letI : Algebra E Γ(Z, W) := (affineGroundConstants p W).hom.toAlgebra
    Γ(Z, V) →ₐ[E] Γ(Z, W) := by
  letI : Algebra E Γ(Z, V) := (affineGroundConstants p V).hom.toAlgebra
  letI : Algebra E Γ(Z, W) := (affineGroundConstants p W).hom.toAlgebra
  refine { __ := (Z.presheaf.map (homOfLE h).op).hom, commutes' := ?_ }
  intro a
  exact congrArg (fun m : CommRingCat.of E ⟶ Γ(Z, W) => m a) (affineGroundConstants_restrict p h)

variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

/-- Exact scalar extension of actual affine sections intertwines the original restrictions. -/
theorem affineSectionTensorEquiv_naturality {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) :
    let : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    let : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
    ∀ z : L ⊗[K] Γ(X, V),
      affineGroundRestriction p ((Opens.map g.base).monotone h)
        (affineSectionTensorEquiv H V hV z) =
        affineSectionTensorEquiv H W hW
          ((Algebra.TensorProduct.map (AlgHom.id K L) (affineGroundRestriction q h)) z) := by
  let : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  dsimp only
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, affineSectionTensorEquiv_tmul,
      affineSectionTensorEquiv_tmul, map_mul]
    have hc := congrArg (fun m : CommRingCat.of L ⟶ Γ(Y, g ⁻¹ᵁ W) => m a)
      (affineGroundConstants_restrict p ((Opens.map g.base).monotone h))
    have hb := congrArg (fun m : Γ(X, V) ⟶ Γ(Y, g ⁻¹ᵁ W) => m b)
      (g.naturality (homOfLE h).op)
    exact congrArg₂ (· * ·) hc hb.symm

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

open WP.Geometry ProjectiveH1

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

abbrev affineGroundStructureModuleSheaf {E : Type u} [CommRing E] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (CommRingCat.of E)) := structureModuleSheaf Z (affineGroundConstantsTop s).hom

/-- Tensor comparison on the actual native structure module sheaf sections. -/
def affinePullbackStructureSectionTensor (V : X.Opens) (hV : IsAffineOpen V) :
    (L ⊗[K] ((affineGroundStructureModuleSheaf q).obj.obj (op V))) ≃ₗ[L]
      (affineGroundStructureModuleSheaf p).obj.obj (op (g ⁻¹ᵁ V)) := by
  letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  letI : Algebra L Γ(Y, g ⁻¹ᵁ V) := (affineGroundConstants p (g ⁻¹ᵁ V)).hom.toAlgebra
  exact (affineSectionTensorEquiv H V hV).toLinearEquiv

/-- The same comparison commutes with the actual structure module sheaf restriction maps. -/
theorem affinePullbackStructureSectionTensor_naturality {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    (z : L ⊗[K] ((affineGroundStructureModuleSheaf q).obj.obj (op V))) :
    ((affineGroundStructureModuleSheaf p).obj.map ((Opens.map g.base).map (homOfLE h)).op).hom
      (affinePullbackStructureSectionTensor H V hV z) =
      affinePullbackStructureSectionTensor H W hW
        (AlgebraTensorModule.lTensor L L
          ((affineGroundStructureModuleSheaf q).obj.map (homOfLE h).op).hom z) := by
  exact affineSectionTensorEquiv_naturality H hV hW h z

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.CurveGenus

universe u v
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i))

/-- Scalar extension commutes with the finite product of actual affine section modules. -/
def affinePullbackFiniteSectionProduct :
    (L ⊗[K] (∀ i, (affineGroundStructureModuleSheaf q).obj.obj (op (V i)))) ≃ₗ[L]
      (∀ i, (affineGroundStructureModuleSheaf p).obj.obj (op (g ⁻¹ᵁ V i))) :=
  (TensorProduct.piRight K L L (fun i => (affineGroundStructureModuleSheaf q).obj.obj (op (V i)))).trans
    (LinearEquiv.piCongrRight (fun i => affinePullbackStructureSectionTensor H (V i) (hV i)))

@[simp]
theorem affinePullbackFiniteSectionProduct_tmul
    (a : L) (s : ∀ i, (affineGroundStructureModuleSheaf q).obj.obj (op (V i))) (i : ι) :
    affinePullbackFiniteSectionProduct H V hV (a ⊗ₜ[K] s) i =
      affinePullbackStructureSectionTensor H (V i) (hV i) (a ⊗ₜ[K] s i) := rfl

end WP.AlgebraicGeometry.CurveGenus
