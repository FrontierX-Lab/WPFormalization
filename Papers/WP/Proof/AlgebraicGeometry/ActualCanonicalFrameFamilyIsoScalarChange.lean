import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIsoComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleAtlasBaseChange

/-! The scalar extension of a transported original affine canonical frame
is the transport of its actual scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}

private abbrev groundMap := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev changed (p : X ⟶ Spec (CommRingCat.of R)) :=
  pullback p (groundMap (R := R) (S := S))
private abbrev old (p : X ⟶ Spec (CommRingCat.of R)) :=
  pullback.fst p (groundMap (R := R) (S := S))
private abbrev base (p : X ⟶ Spec (CommRingCat.of R)) :=
  pullback.snd p (groundMap (R := R) (S := S))

/-- The affine canonical frame data independently of its chosen point. -/
private structure FramePresentation (p : X ⟶ Spec (CommRingCat.of R)) where
  ring : CommRingCat.{0}
  ground : Algebra R ring
  chart : Spec ring ⟶ X
  projection_eq : letI := ground
    chart ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R ring))
  line : letI := ground
    ActualRelativeAffineCanonicalLine R ring
  frame : letI := ground
    ring ≃ₗ[ring] line.coefficientModule

private def framePresentation {x : X} (F : ActualRelativeCanonicalModuleFrame p x) :
    FramePresentation p :=
  ⟨F.ring, F.ground, F.toOriginal, F.projection_eq, F.line, F.frame⟩

private theorem framePresentation_injective (x : X) :
    Function.Injective (@framePresentation R _ X p x) := by
  intro F G h
  cases F
  cases G
  cases h
  rfl

private def FramePresentation.transport (A : FramePresentation p) (e : Y ≅ X) (he : e.hom ≫ p = q) :
    FramePresentation q :=
  { ring := A.ring
    ground := A.ground
    chart := A.chart ≫ e.inv
    projection_eq := by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, A.projection_eq]
    line := A.line
    frame := A.frame }

private def FramePresentation.change (A : FramePresentation p) :
    FramePresentation (base (S := S) p) := by
  let := A.ground
  let C := S ⊗[R] A.ring
  let u := Spec.map (CommRingCat.ofHom (algebraMap A.ring C))
  let v := Spec.map (CommRingCat.ofHom (algebraMap S C))
  have h : (u ≫ A.chart) ≫ p = v ≫ groundMap (R := R) (S := S) := by
    rw [Category.assoc, A.projection_eq]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R S A.ring)).flip.w
  exact
    { ring := CommRingCat.of C
      ground := inferInstance
      chart := pullback.lift (u ≫ A.chart) v h
      projection_eq := pullback.lift_snd _ _ _
      line := A.line.affineBaseChange S
      frame := ActualRelativeAffineCanonicalLine.extensionFrame A.frame ≪≫ₗ
        A.line.affineBaseChangeCoefficient S }

variable (e : Y ≅ X) (he : e.hom ≫ p = q)
  (e' : changed (S := S) q ≅ changed (S := S) p)
  (he' : e'.hom ≫ base (S := S) p = base (S := S) q)
  (hCart : e'.hom ≫ old (S := S) p = old (S := S) q ≫ e.hom)

include hCart in
private theorem FramePresentation.change_transport (A : FramePresentation p) :
    ((A.transport e he).change (S := S)) = (A.change (S := S)).transport e' he' := by
  have h₁ : e'.inv ≫ old (S := S) q = old (S := S) p ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, ← hCart, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h₂ : e'.inv ≫ base (S := S) q = base (S := S) p := by
    rw [← he', Iso.inv_hom_id_assoc]
  have hchart : (A.transport e he).change.chart =
      ((A.change (S := S)).transport e' he').chart := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ old (S := S) q =
        (pullback.lift _ _ _ ≫ e'.inv) ≫ old (S := S) q
      rw [Category.assoc, h₁, ← Category.assoc, pullback.lift_fst, pullback.lift_fst,
        Category.assoc]
      rfl
    · change pullback.lift _ _ _ ≫ base (S := S) q =
        (pullback.lift _ _ _ ≫ e'.inv) ≫ base (S := S) q
      rw [Category.assoc, h₂, pullback.lift_snd, pullback.lift_snd]
      rfl
  cases A
  unfold FramePresentation.change FramePresentation.transport at hchart ⊢
  simp only at hchart ⊢
  simp only [hchart]

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

include hCart in
/-- In the actual Cartesian square of an isomorphism, extending scalars
commutes with pulling the original canonical atlas across the isomorphism. -/
theorem actualCanonicalModuleFrame_baseChange_transportIso :
    actualCanonicalModuleFrame_baseChange (S := S)
        (actualCanonicalModuleAtlas_transportIsoFrames e he F) =
      actualCanonicalModuleAtlas_transportIsoFrames e' he'
        (actualCanonicalModuleFrame_baseChange (S := S) F) := by
  funext y
  apply framePresentation_injective y
  have hpoint : e.hom (old (S := S) q y) = old (S := S) p (e'.hom y) := by
    exact (congrArg (fun a : changed (S := S) q ⟶ X => a y) hCart).symm
  change ((framePresentation (F (e.hom (old (S := S) q y)))).transport e he).change (S := S) =
    ((framePresentation (F (old (S := S) p (e'.hom y)))).change (S := S)).transport e' he'
  rw [FramePresentation.change_transport e he e' he' hCart, hpoint]

end WP.AlgebraicGeometry.MarkedCurves
