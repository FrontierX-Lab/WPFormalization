import Papers.WP.Proof.AlgebraicGeometry.ActualGluedCurveFlatGeometricallyReduced
import Mathlib.RingTheory.Localization.BaseChange

/-! Properness of a schematic image from the sections on the inverse images of
affine charts. The target may have an infinitely generated homogeneous ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem finiteOfComposite {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [IsNoetherianRing A] (u : A →+* B) (v : B →+* D) (hv : Function.Injective v)
    (h : (v.comp u).Finite) : u.Finite := by
  let _ : Algebra A B := u.toAlgebra
  let _ : Algebra A D := (v.comp u).toAlgebra
  let _ : Module.Finite A D := h
  let j : B →ₗ[A] D := {
    toFun := v
    map_add' := v.map_add
    map_smul' := fun a b => by
      change v (a • b) = a • v b
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl }
  exact Module.Finite.of_injective j hv

variable {X Y S : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]

/-- On each actual image chart, finiteness of the source sections over a Noetherian
ring implies finiteness of the coordinate ring of the scheme-theoretic image. -/
theorem actualSchematicImageChart_finite (U : Y.affineOpens)
    (A : CommRingCat.{0}) [IsNoetherianRing A] (b : A ⟶ Γ(f.image, f.imageι ⁻¹ᵁ U.val))
    (hb : (b ≫ f.toImage.app (f.imageι ⁻¹ᵁ U.val)).hom.Finite) :
    b.hom.Finite :=
  finiteOfComposite b.hom (f.toImage.app (f.imageι ⁻¹ᵁ U.val)).hom
    (f.toImage_app_injective U) hb

/-- If the inverse-image charts have finite modules of sections over the indicated
finite-type coordinate rings, the actual separated image of a proper source is
proper. No finiteness or properness of the ambient scheme is required. -/
theorem actualSchematicImage_proper_of_chartSections [IsAffine S] (p : f.image ⟶ S)
    [IsSeparated p] [Surjective f.toImage] [IsProper (f.toImage ≫ p)]
    {ι : Type} (U : ι → Y.affineOpens) (hU : ⨆ i, f.imageι ⁻¹ᵁ (U i).val = ⊤)
    (A : ι → CommRingCat.{0}) [∀ i, IsNoetherianRing (A i)]
    (a : ∀ i, Γ(S, ⊤) ⟶ A i) (b : ∀ i, A i ⟶ Γ(f.image, f.imageι ⁻¹ᵁ (U i).val))
    (ha : ∀ i, (a i).hom.FiniteType)
    (hbase : ∀ i, a i ≫ b i = p.appLE ⊤ (f.imageι ⁻¹ᵁ (U i).val) le_top)
    (hfinite : ∀ i, (b i ≫ f.toImage.app (f.imageι ⁻¹ᵁ (U i).val)).hom.Finite) :
    IsProper p := by
  let V : ι → f.image.affineOpens := fun i =>
    ⟨_, (U i).property.preimage f.imageι⟩
  let _ : LocallyOfFiniteType p := by
    apply HasRingHomProperty.of_iSup_eq_top (P := @LocallyOfFiniteType) (f := p) V hU
    intro i
    change (p.appLE ⊤ (f.imageι ⁻¹ᵁ (U i).val) le_top).hom.FiniteType
    rw [← hbase i, CommRingCat.hom_comp]
    exact (actualSchematicImageChart_finite f (U i) (A i) (b i) (hfinite i)).to_finiteType.comp
      (ha i)
  let _ : UniversallyClosed p := UniversallyClosed.of_comp_surjective f.toImage p
  exact { }

end WP.AlgebraicGeometry.MarkedCurves
