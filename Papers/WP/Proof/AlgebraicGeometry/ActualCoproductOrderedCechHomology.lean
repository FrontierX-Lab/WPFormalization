import Papers.WP.Proof.AlgebraicGeometry.ActualCoproductOpenSections
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundStructurePushforward
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechSectionExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The ordered Čech complex on a finite coproduct is the product of component complexes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {ι : Type} (N : ι → Scheme.{0})
  (p : (∐ N) ⟶ Spec (CommRingCat.of K)) {m : ℕ} (U : Fin m → (∐ N).Opens)

private abbrev whole := actualFiniteOrderedCechComplex (affineGroundStructureModuleSheaf p) U
private abbrev component (i : ι) :=
  actualFiniteOrderedCechComplex (actualGroundStructurePushforward p (Sigma.ι N i)) U
private abbrev restriction (i : ι) :=
  actualOrderedCechHom U (actualGroundStructurePushforwardUnit p (Sigma.ι N i))
private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev Utuple {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)

private def openGroundEquiv (V : (∐ N).Opens) :
    (affineGroundStructureModuleSheaf p).obj.obj (op V) ≃ₗ[K]
      (∀ i, (actualGroundStructurePushforward p (Sigma.ι N i)).obj.obj (op V)) := by
  let E : (affineGroundStructureModuleSheaf p).obj.obj (op V) ≃+
      (∀ i, (actualGroundStructurePushforward p (Sigma.ι N i)).obj.obj (op V)) :=
    (actualCoproductOpenSectionsEquiv N V).toAddEquiv
  refine { __ := E, map_smul' := ?_ }
  intro c x
  funext i
  let a := (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app (op V)
  have read (t : (affineGroundStructureModuleSheaf p).obj.obj (op V)) : E t i = a t := by
    change actualCoproductOpenSectionsEquiv N V t i =
      (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app (op V) t
    rw [actualCoproductOpenSectionsEquiv_apply, actualGroundStructurePushforwardUnit_app]
  change E (c • x) i = c • E x i
  calc
    E (c • x) i = a (c • x) := read _
    _ = c • a x := a.hom.map_smul c x
    _ = c • E x i := congrArg (c • ·) (read x).symm

private theorem openGroundEquiv_apply (V : (∐ N).Opens)
    (s : (affineGroundStructureModuleSheaf p).obj.obj (op V)) (i : ι) :
    openGroundEquiv N p V s i =
      (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app (op V) s := by
  change actualCoproductOpenSectionsEquiv N V s i = _
  rw [actualCoproductOpenSectionsEquiv_apply, actualGroundStructurePushforwardUnit_app]

private def degreeEquiv (n : ℕ) :
    (whole N p U).X n ≃ₗ[K] (∀ i, (component N p U i).X n) where
  toFun x i := (restriction N p U i).f n x
  invFun x s := (openGroundEquiv N p (Utuple N U s)).symm (fun i => x i s)
  left_inv x := by
    funext s
    change (openGroundEquiv N p (Utuple N U s)).symm
      (fun i => (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app
        (op (Utuple N U s)) (x s)) = x s
    have hSections :
        (fun i => (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app
          (op (Utuple N U s)) (x s)) = openGroundEquiv N p (Utuple N U s) (x s) :=
      funext (fun i => (openGroundEquiv_apply N p (Utuple N U s) (x s) i).symm)
    rewrite [hSections]
    exact (openGroundEquiv N p (Utuple N U s)).symm_apply_apply (x s)
  right_inv x := by
    funext i s
    change (actualGroundStructurePushforwardUnit p (Sigma.ι N i)).hom.app (op (Utuple N U s))
      ((openGroundEquiv N p (Utuple N U s)).symm (fun j => x j s)) = x i s
    rw [← openGroundEquiv_apply, LinearEquiv.apply_symm_apply]
  map_add' x y := by
    funext i
    exact ((restriction N p U i).f n).hom.map_add x y
  map_smul' c x := by
    funext i
    exact ((restriction N p U i).f n).hom.map_smul c x

private def cechProduct : IsLimit (Fan.mk (whole N p U) (restriction N p U)) := by
  apply HomologicalComplex.isLimitOfEval
  intro n
  let eval := HomologicalComplex.eval (ModuleCat K) (ComplexShape.up ℕ) n
  refine (isLimitMapConeFanMkEquiv eval (component N p U) (restriction N p U)).symm ?_
  let terms := fun i => (component N p U i).X n
  let e := (degreeEquiv N p U n).toModuleIso
  let target := ModuleCat.HasLimit.productLimitCone terms
  let comparison : Fan.mk ((whole N p U).X n) (fun i => (restriction N p U i).f n) ≅ target.cone :=
    Fan.ext e (fun _ => rfl)
  exact IsLimit.ofIsoLimit target.isLimit comparison.symm

/-- Ordered Čech cohomology on the actual finite disjoint union identifies
with the product of the component cohomologies on the same inverse-image opens. -/
def actualCoproductOrderedCechHomologyEquiv [Finite ι] (n : ℕ) :
    (whole N p U).homology n ≃ₗ[K] (∀ i, (component N p U i).homology n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n
  let compar := isLimitFanMkObjOfIsLimit H (component N p U) (restriction N p U) (cechProduct N p U)
  let terms := fun i => (component N p U i).homology n
  let target := ModuleCat.HasLimit.productLimitCone terms
  exact (compar.conePointUniqueUpToIso target.isLimit).toLinearEquiv

end WP.AlgebraicGeometry.MarkedCurves
