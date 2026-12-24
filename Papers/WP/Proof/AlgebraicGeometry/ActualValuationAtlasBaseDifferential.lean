import Papers.WP.Proof.AlgebraicGeometry.ActualValuationDerivativeTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso

/-! Affine differential sections commute with actual change of ground
and marked isomorphisms in the canonical atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

open CategoryTheory.Limits ActualRelativeCanonicalModuleFrame
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Assembly

variable (f : Y ⟶ X) (G H : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
  (h : ∀ y, f ⁻¹ᵁ (F (f y)).originalOpen = (G y).originalOpen)

private abbrev T (y z : Y) := (F (f y)).originalOpen ⊓ (F (f z)).originalOpen

set_option maxHeartbeats 1800000 in
-- First read the aligned inverse image, then change the chart choice on a smaller affine.
private theorem adjoint
    (ht : ∀ y z : Y, ∀ hV : IsAffineOpen (f ⁻¹ᵁ T F f y z),
      f.app (T F f y z) (actualCanonicalModuleIndexedTransition F (f y) (f z)) =
        ((G z).transition (G y) hV ((f.preimage_mono inf_le_right).trans (h z).le)
          ((f.preimage_mono inf_le_left).trans (h y).le) : Γ(Y, f ⁻¹ᵁ T F f y z)))
    {y : Y} {W : X.Opens} {U : Y.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen (f ⁻¹ᵁ W)) (hU : IsAffineOpen U) (i : W ≤ (F (f y)).originalOpen)
    (j : U ≤ (H y).originalOpen) (k : U ≤ f ⁻¹ᵁ W) (a : Γ(X,W))
    (hd : (G y).overlapDifferentialCoefficient hV ((f.preimage_mono i).trans (h y).le)
      (f.app W a) = f.app W ((F (f y)).overlapDifferentialCoefficient hW i a)) :
    (actualCanonicalModuleAtlasLine H).presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions f F G h ht ≪≫
          actualCanonicalModuleAtlasLine_choiceIso G H).hom).val.app (op W)
            (actualValuationAtlasDerivative F hW i a)) =
      actualValuationAtlasDerivative H hU j (f.appLE W U k a) := by
  let r := (f.preimage_mono i).trans (h y).le
  let u := actualValuationAtlasDerivative F hW i a
  let c := actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions f F G h ht
  let d := (actualCanonicalModuleAtlasLine_choiceIso G H).hom
  let w := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c.hom).val.app (op W) u
  have hw : w = actualValuationAtlasDerivative G hV r (f.app W a) := by
    apply (actualCanonicalModuleAtlasLine_sectionFrame G r).injective
    refine Eq.trans ?_ (hd.symm.trans
      (actualValuationAtlasDerivative_coefficient G hV r _).symm)
    refine Eq.trans ?_ (congrArg (f.app W) (actualValuationAtlasDerivative_coefficient F hW i a))
    unfold w c actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions
    apply actualValuationAtlas_aligned_adj
  rw [Iso.trans_hom,Adjunction.homEquiv_naturality_right]
  change (actualCanonicalModuleAtlasLine H).presheaf.map (homOfLE k).op
    (d.val.app (op (f ⁻¹ᵁ W)) w) = _
  rw [hw]
  refine (ConcreteCategory.congr_hom (d.val.naturality (homOfLE k).op)
    (actualValuationAtlasDerivative G hV r (f.app W a))).symm.trans ?_
  change d.val.app (op U) ((actualCanonicalModuleAtlasLine G).presheaf.map (homOfLE k).op
    (actualValuationAtlasDerivative G hV r (f.app W a))) = _
  rw [actualValuationAtlasDerivative_restrict G hV hU]
  exact actualValuationAtlasDerivative_choice G H hU _ j _

end Assembly

section Iso

variable {r : Y ⟶ Spec (CommRingCat.of R)} (e : Y ≅ X) (he : e.hom ≫ p = r)
  (H : ∀ y : Y, ActualRelativeCanonicalModuleFrame r y)

set_option maxHeartbeats 1700000 in
-- The transported chart has the same coordinate ring and the same generator.
/-- A marked isomorphism transports the actual fundamental differential. -/
theorem actualValuationAtlasDerivative_familyIso
    {y : Y} {W : X.Opens} {U : Y.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen (e.hom ⁻¹ᵁ W)) (hU : IsAffineOpen U) (i : W ≤ (F (e.hom y)).originalOpen)
    (j : U ≤ (H y).originalOpen) (k : U ≤ e.hom ⁻¹ᵁ W) (a : Γ(X,W)) :
    (actualCanonicalModuleAtlasLine H).presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction e.hom).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_familyIso e he F H).hom).val.app (op W)
            (actualValuationAtlasDerivative F hW i a)) =
      actualValuationAtlasDerivative H hU j (e.hom.appLE W U k a) := by
  unfold actualCanonicalModuleAtlasLine_familyIso
  apply adjoint F e.hom _ H _ _ hW hV hU i j k
  let A := F (e.hom y)
  apply actualValuationDerivative_transport A (A.transportIso e he) e.hom (𝟙 A.ring)
  · change Spec.map (𝟙 A.ring) ≫ A.toOriginal = (A.toOriginal ≫ e.inv) ≫ e.hom
    rw [Spec.map_id,Category.id_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · intro a
    rfl

end Iso

section Scalar

variable [Algebra R S]

private abbrev T' (p : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] :=
  pullback p (Spec.algebraMap R S)

private abbrev f' (p : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] :=
  pullback.fst p (Spec.algebraMap R S)

private abbrev q' (p : X ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] :=
  pullback.snd p (Spec.algebraMap R S)

private theorem separated' : (T' p S).IsSeparated := by
  constructor
  rw [← terminal.comp_from (q' p S)]
  infer_instance

attribute [local instance] separated'

private theorem scalarCoefficient {A : Type} [CommRing A] [Algebra R A]
    (L : ActualRelativeAffineCanonicalLine R A) (D' : A ≃ₗ[A] L.coefficientModule)
    (a : A) :
    (extensionFrame D' ≪≫ₗ L.affineBaseChangeCoefficient S).symm
      ((L.affineBaseChange S).fundamental (D S (S ⊗[R] A) (algebraMap A (S ⊗[R] A) a))) =
      algebraMap A (S ⊗[R] A) (D'.symm (L.fundamental (D R A a))) := by
  let E := extensionFrame D' ≪≫ₗ L.affineBaseChangeCoefficient S
  let b := D'.symm (L.fundamental (D R A a))
  have hb : L.fundamental (D R A a) = b • D' 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
    exact (D'.apply_symm_apply _).symm
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  have h := L.affineBaseChangeCoefficient_fundamental S 1 a
  rw [one_smul,hb,TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one] at h
  exact h.symm

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
-- On a scalar-changed chart the original coefficient map preserves the fundamental map.
/-- Fundamental derivatives over an arbitrary affine ground commute with
the original change of ground isomorphism on the canonical atlas. -/
theorem actualValuationAtlasDerivative_baseChange
    (H : ∀ y : T' p S, ActualRelativeCanonicalModuleFrame (q' p S) y)
    {y : T' p S} {W : X.Opens} {U : (T' p S).Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen (f' p S ⁻¹ᵁ W)) (hU : IsAffineOpen U)
    (i : W ≤ (F (f' p S y)).originalOpen) (j : U ≤ (H y).originalOpen)
    (k : U ≤ f' p S ⁻¹ᵁ W) (a : Γ(X,W)) :
    (actualCanonicalModuleAtlasLine H).presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction (f' p S)).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_baseChangeIso F H).hom).val.app (op W)
            (actualValuationAtlasDerivative F hW i a)) =
      actualValuationAtlasDerivative H hU j ((f' p S).appLE W U k a) := by
  unfold actualCanonicalModuleAtlasLine_baseChangeIso
  apply adjoint F (f' p S) _ H _ _ hW hV hU i j k
  let A := F (f' p S y)
  let _ := A.ground
  let B := actualCanonicalModuleFrame_baseChange (S := S) F y
  let μ := CommRingCat.ofHom (algebraMap A.ring (S ⊗[R] A.ring))
  apply actualValuationDerivative_transport A B (f' p S) μ
  · exact (A.scalarChangeChart_isPullback (S := S)).w
  · exact scalarCoefficient (S := S) A.line A.frame

end Scalar

end WP.AlgebraicGeometry.MarkedCurves
