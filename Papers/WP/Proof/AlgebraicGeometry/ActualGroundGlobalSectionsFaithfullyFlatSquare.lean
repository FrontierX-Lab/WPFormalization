import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFlatBaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Stability

/-! Surjectivity descends across the actual global-section square after faithfully flat
extension of either an arbitrary scalar map or a quotient of the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]

private abbrev B (R A T : Type) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] := A ⊗[R] T

private def tensorThrough {N : Type} [AddCommGroup N] [Module A N] :
    let _ : Module R N := Module.compHom N (algebraMap R A)
    T ⊗[R] N ≃ₗ[R] B R A T ⊗[A] N := by
  let : Module R N := Module.compHom N (algebraMap R A)
  let : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (TensorProduct.comm R T N).trans <|
    (AlgebraTensorModule.cancelBaseChange R A A N T).symm.restrictScalars R ≪≫ₗ
      (TensorProduct.comm A N (B R A T)).restrictScalars R

private theorem tensorThrough_tmul {N : Type} [AddCommGroup N] [Module A N] (t : T) (n : N) :
    let _ : Module R N := Module.compHom N (algebraMap R A)
    tensorThrough (R := R) (A := A) (t ⊗ₜ[R] n) =
      ((1 : A) ⊗ₜ[R] t) ⊗ₜ[A] n := by
  let : Module R N := Module.compHom N (algebraMap R A)
  let : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  simp [tensorThrough]

variable {X Y X' Y' : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {q' : X' ⟶ Spec (CommRingCat.of T)} {p' : Y' ⟶ Spec (CommRingCat.of (B R A T))}
  {u : Y ⟶ X} {v : X' ⟶ X} {w : Y' ⟶ Y} {u' : Y' ⟶ X'}
  (hu : u ≫ q = p ≫ Spec.algebraMap R A) (hu' : u' ≫ q' = p' ≫ Spec.algebraMap T (B R A T))
  (Hv : IsPullback v q' q (Spec.algebraMap R T))
  (Hw : IsPullback w p' p (Spec.algebraMap A (B R A T)))
  (M : X.Modules) (N : Y.Modules) (M' : X'.Modules) (N' : Y'.Modules)
  (α : (Scheme.Modules.pullback u).obj M ⟶ N)
  (β : (Scheme.Modules.pullback u').obj M' ⟶ N')
  (e : (Scheme.Modules.pullback v).obj M ⟶ M')
  (f : (Scheme.Modules.pullback w).obj N ⟶ N')

private abbrev source := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)
private abbrev target := ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op ⊤)
private abbrev pullOriginal := actualGroundPullbackSection q p u hu M N α ⊤
private abbrev pullExtended := actualGroundPullbackSection q' p' u' hu' M' N' β ⊤
private abbrev sourceChange := actualGroundPullbackSection q q' v Hv.w M M' e ⊤
private abbrev targetChange := actualGroundPullbackSection p p' w Hw.w N N' f ⊤

set_option maxHeartbeats 1700000 in
-- The four genuine section maps have different scalar rings, as does the iterated tensor.
/-- The original pullback map on global sections is surjective if its scalar extension
is surjective. The two flat base-change squares use the actual modules and their
specified isomorphisms, and the equality is on the actual section pullbacks.
The bottom scalar ring is literally the pushout `A ⊗[R] T`, so `A` may be a quotient
of `R` with no flatness hypothesis. -/
theorem actualGroundPullbackTopSections_surjective_of_faithfullyFlat_square
    [Module.FaithfullyFlat R T]
    [M.IsQuasicoherent] [N.IsQuasicoherent] [IsIso e] [IsIso f]
    [QuasiCompact q] [IsSeparated q] [QuasiCompact p] [IsSeparated p]
    (hComm : ∀ s : source (q := q) M,
      pullExtended hu' M' N' β (sourceChange Hv M M' e s) =
        targetChange Hw N N' f (pullOriginal hu M N α s))
    (hs : Function.Surjective (pullExtended hu' M' N' β)) :
    Function.Surjective (pullOriginal hu M N α) := by
  let P := source (q := q) M
  let Q := target (p := p) N
  let : Module R Q := Module.compHom Q (algebraMap R A)
  let : IsScalarTower R A Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let φ : P →ₗ[R] Q :=
    { toFun := pullOriginal hu M N α
      map_add' := map_add _
      map_smul' := fun r s => (pullOriginal hu M N α).map_smulₛₗ r s }
  let V := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hv M M' e
  let : Module.Flat A (B R A T) := Module.Flat.baseChange R A T
  let W := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hw N N' f
  let θ : T ⊗[R] Q ≃ₗ[R] B R A T ⊗[A] Q := tensorThrough
  have hTensor (x : T ⊗[R] P) :
      pullExtended hu' M' N' β (V x) = W (θ ((φ.lTensor T) x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul t s =>
      change pullExtended hu' M' N' β
          (actualGroundPullbackSectionTensor q q' v Hv.w M M' e ⊤ (t ⊗ₜ[R] s)) =
        actualGroundPullbackSectionTensor p p' w Hw.w N N' f ⊤
          (tensorThrough ((φ.lTensor T) (t ⊗ₜ[R] s)))
      rw [LinearMap.lTensor_tmul, tensorThrough_tmul, actualGroundPullbackSectionTensor_tmul,
        actualGroundPullbackSectionTensor_tmul, LinearMap.map_smulₛₗ]
      rw [show (algebraMap T (B R A T) t) = (1 : A) ⊗ₜ[R] t from rfl]
      exact congrArg (((1 : A) ⊗ₜ[R] t) • ·) (hComm s)
    | add x y hx hy => simp only [map_add, hx, hy]
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R T φ).mp
  intro z
  obtain ⟨y, hy⟩ := hs (W (θ z))
  obtain ⟨x, hx⟩ := V.surjective y
  have hh := (congrArg (pullExtended hu' M' N' β) hx).trans hy
  exact ⟨x, θ.injective (W.injective ((hTensor x).symm.trans hh))⟩

end WP.AlgebraicGeometry.MarkedCurves
