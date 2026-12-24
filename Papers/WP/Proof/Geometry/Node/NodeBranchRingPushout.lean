import Papers.WP.Proof.Geometry.Node.NodeCoordinateEquivalence
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual two affine branch coordinate maps have categorical pushout K,
with both maps K[T]→K equal to the existing evaluation at zero. -/
noncomputable section
namespace WP.Geometry.NodeIntersection
open Polynomial CategoryTheory CategoryTheory.Limits

variable (K : Type*) [CommRing K] [IsDomain K]

def leftMap : CommRingCat.of (NodeAlgebra.CoordinateRing K) ⟶ CommRingCat.of K[X] :=
  CommRingCat.ofHom (NodeAlgebra.leftBranch K).toRingHom

def rightMap : CommRingCat.of (NodeAlgebra.CoordinateRing K) ⟶ CommRingCat.of K[X] :=
  CommRingCat.ofHom (NodeAlgebra.rightBranch K).toRingHom

def originMap : CommRingCat.of K[X] ⟶ CommRingCat.of K :=
  CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom

theorem origin_condition : leftMap K ≫ originMap K = rightMap K ≫ originMap K := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact NodeAlgebra.nodeResidue_eq_right K a

def branchCocone : PushoutCocone (leftMap K) (rightMap K) :=
  PushoutCocone.mk (originMap K) (originMap K) (origin_condition K)

private theorem compatible_kills_X {S : CommRingCat} (u v : CommRingCat.of K[X] ⟶ S)
    (h : leftMap K ≫ u = rightMap K ≫ v) : u X = 0 ∧ v X = 0 := by
  have hx := congrArg (fun f : CommRingCat.of (NodeAlgebra.CoordinateRing K) ⟶ S =>
    f (NodeAlgebra.xClass K)) h
  have hy := congrArg (fun f : CommRingCat.of (NodeAlgebra.CoordinateRing K) ⟶ S =>
    f (NodeAlgebra.yClass K)) h
  change u (NodeAlgebra.leftBranch K (NodeAlgebra.xClass K)) =
    v (NodeAlgebra.rightBranch K (NodeAlgebra.xClass K)) at hx
  change u (NodeAlgebra.leftBranch K (NodeAlgebra.yClass K)) =
    v (NodeAlgebra.rightBranch K (NodeAlgebra.yClass K)) at hy
  simp only [NodeAlgebra.leftBranch_xClass, NodeAlgebra.rightBranch_xClass,
    NodeAlgebra.leftBranch_yClass, NodeAlgebra.rightBranch_yClass, map_zero] at hx hy
  exact ⟨hx, hy.symm⟩

private theorem compatible_constants {S : CommRingCat} (u v : CommRingCat.of K[X] ⟶ S)
    (h : leftMap K ≫ u = rightMap K ≫ v) (c : K) : u (C c) = v (C c) := by
  have hc := congrArg (fun f : CommRingCat.of (NodeAlgebra.CoordinateRing K) ⟶ S =>
    f (algebraMap K (NodeAlgebra.CoordinateRing K) c)) h
  change u (NodeAlgebra.leftBranch K (algebraMap K (NodeAlgebra.CoordinateRing K) c)) =
    v (NodeAlgebra.rightBranch K (algebraMap K (NodeAlgebra.CoordinateRing K) c)) at hc
  simpa only [AlgHom.commutes, Polynomial.algebraMap_eq] using hc

def branchCocone_isColimit : IsColimit (branchCocone K) :=
  PushoutCocone.isColimitAux' _ fun t => by
    let d : CommRingCat.of K ⟶ t.pt := CommRingCat.ofHom (t.inl.hom.comp Polynomial.C)
    have hx := compatible_kills_X K t.inl t.inr t.condition
    have hleft : originMap K ≫ d = t.inl := by
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change t.inl (C ((C c : K[X]).coeff 0)) = t.inl (C c)
        rw [coeff_C_zero]
      · change t.inl (C ((X : K[X]).coeff 0)) = t.inl X
        simpa only [coeff_X_zero, map_zero] using hx.1.symm
    have hright : originMap K ≫ d = t.inr := by
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change t.inl (C ((C c : K[X]).coeff 0)) = t.inr (C c)
        rw [coeff_C_zero]
        exact compatible_constants K t.inl t.inr t.condition c
      · change t.inl (C ((X : K[X]).coeff 0)) = t.inr X
        simpa only [coeff_X_zero, map_zero] using hx.2.symm
    refine ⟨d, hleft, hright, ?_⟩
    intro m hm _
    change CommRingCat.of K ⟶ t.pt at m
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    have hc := congrArg (fun f : CommRingCat.of K[X] ⟶ t.pt => f (C c)) hm
    change m c = t.inl (C c)
    change m ((C c : K[X]).coeff 0) = t.inl (C c) at hc
    rw [coeff_C_zero] at hc
    exact hc

theorem branch_isPushout : IsPushout (leftMap K) (rightMap K) (originMap K) (originMap K) :=
  IsPushout.of_isColimit (branchCocone_isColimit K)

end WP.Geometry.NodeIntersection
