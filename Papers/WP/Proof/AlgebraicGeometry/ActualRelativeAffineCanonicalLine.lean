import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCanonicalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalUniqueness

/-! Actual affine smooth and nodal lines have canonical comparisons
determined by the same original relative fundamental differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

/-- The actual affine relative line has either the smooth Kähler
presentation or a genuine faithfully flat affine node chart. -/
inductive ActualRelativeAffineCanonicalLine (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1
  | smooth (smooth : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  | nodal (C B : Type) [CommRing C] [CommRing B] [Algebra R B] [Algebra A B]
      [IsScalarTower R A B] [Algebra.Etale A B] [Module.FaithfullyFlat A B]
      (chart : ActualAffineRelativeNodeChartMaps R C B)

namespace ActualRelativeAffineCanonicalLine

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private theorem formallySmooth_of_relativeOne
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Algebra.FormallySmooth R A := by
  let := h
  have hSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    SmoothOfRelativeDimension.smooth 1 _
  let : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSmooth)
  infer_instance

private abbrev nodeModule {C B : Type} [CommRing C] [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.Etale A B] [Module.FaithfullyFlat A B]
    (c : ActualAffineRelativeNodeChartMaps R C B) :=
  recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)

/-- The literal coefficient module of the indicated affine relative line. -/
def coefficientModule (L : ActualRelativeAffineCanonicalLine R A) : ModuleCat A := by
  cases L with
  | smooth _ => exact ModuleCat.of A Ω[A⁄R]
  | @nodal C B _ _ _ _ _ _ _ c => exact nodeModule (A := A) (C := C) (B := B) c

/-- The original relative differential has its actual canonical image
in the indicated affine line. -/
def fundamental (L : ActualRelativeAffineCanonicalLine R A) : Ω[A⁄R] →ₗ[A] L.coefficientModule := by
  cases L with
  | smooth _ => exact LinearMap.id
  | @nodal C B _ _ _ _ _ _ _ c =>
    exact actualEtaleNodeAdjunctionFundamental_descended (A := A) (C := C) (B := B) c

/-- The exact relative line sheaf on the original affine scheme. -/
def sheaf (L : ActualRelativeAffineCanonicalLine R A) : (Spec (CommRingCat.of A)).Modules :=
  tilde (R := CommRingCat.of A) L.coefficientModule

/-- Morphisms into an original framed line are determined by their
action on the original fundamental differential. -/
theorem fundamental_comp_injective (L : ActualRelativeAffineCanonicalLine R A) {M : Type}
    [AddCommGroup M] [Module A M] (targetFrame : A ≃ₗ[A] M) :
    Function.Injective (fun f : L.coefficientModule →ₗ[A] M => f.comp L.fundamental) := by
  cases L with
  | smooth _ =>
    intro f g h
    simpa only [fundamental, LinearMap.comp_id] using h
  | @nodal C B _ _ _ _ _ _ _ c =>
    let idB : B ≃ₗ[B] B ⊗[A] A := (TensorProduct.AlgebraTensorModule.rid A B B).symm
    let frameB : B ≃ₗ[B] B ⊗[A] M := idB ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) targetFrame
    exact actualEtaleNodeAdjunctionFundamental_comp_injective c frameB

/-- Any two genuine affine presentations on this same original ground
have a comparison carrying the original fundamental differential. -/
def compare (L M : ActualRelativeAffineCanonicalLine R A) :
    {e : L.coefficientModule ≃ₗ[A] M.coefficientModule //
      e.toLinearMap.comp L.fundamental = M.fundamental} := by
  cases L with
  | smooth h =>
    letI := formallySmooth_of_relativeOne h
    cases M with
    | smooth _ => exact ⟨LinearEquiv.refl A _, rfl⟩
    | @nodal C B _ _ _ _ _ _ _ c =>
      let e := actualEtaleNodeAdjunctionFundamental_smoothIso (A := A) c
      exact ⟨e, rfl⟩
  | @nodal C B _ _ _ _ _ _ _ c =>
    cases M with
    | smooth h =>
      letI := formallySmooth_of_relativeOne h
      let e := actualEtaleNodeAdjunctionFundamental_smoothIso (A := A) c
      refine ⟨e.symm, ?_⟩
      apply LinearMap.ext
      intro ω
      exact e.symm_apply_apply ω
    | @nodal D E _ _ _ _ _ _ _ d =>
      let ec := recoveredAffineLineOfCechUnit_invariantKernel (actualEtaleNodeAdjunctionCechUnit (A := A) c)
        (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
      let ed := recoveredAffineLineOfCechUnit_invariantKernel (actualEtaleNodeAdjunctionCechUnit (A := A) d)
        (actualEtaleNodeAdjunctionCechUnit_diag d) (actualEtaleNodeAdjunctionCechUnit_cocycle d)
      let e := actualEtaleNodeAdjunctionInvariant_compare (A := A) c d
      refine ⟨ec ≪≫ₗ e.val ≪≫ₗ ed.symm, ?_⟩
      apply LinearMap.ext
      intro ω
      change ed.symm (e.val (ec (ec.symm (actualEtaleNodeAdjunctionFundamental_invariant c ω)))) =
        ed.symm (actualEtaleNodeAdjunctionFundamental_invariant d ω)
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg ed.symm (DFunLike.congr_fun e.property ω)

/-- Comparisons of three affine presentations are coherent wherever the
target has its actual Zariski frame. -/
theorem compare_cocycle (L M N : ActualRelativeAffineCanonicalLine R A)
    (frame : A ≃ₗ[A] N.coefficientModule) :
    (compare L M).val ≪≫ₗ (compare M N).val = (compare L N).val := by
  apply LinearEquiv.toLinearMap_injective
  apply fundamental_comp_injective L frame
  change ((compare M N).val.toLinearMap.comp (compare L M).val.toLinearMap).comp L.fundamental =
    (compare L N).val.toLinearMap.comp L.fundamental
  rw [LinearMap.comp_assoc, (compare L M).property, (compare M N).property, (compare L N).property]

end ActualRelativeAffineCanonicalLine
end WP.AlgebraicGeometry
