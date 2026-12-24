import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeParameter

/-! Realizing local orders of a meromorphic canonical generator as Čech defects. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [X.IsSeparated] {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

variable {W : X.Opens} (j : X) {i : X}

def regular : ((frame A j).symm).Presentation (A j).originalOpen 0 where
  denominator := LinearMap.id
  numerator := ((frame A j).symm.equiv le_rfl).toLinearMap
  a := 0
  b := 0
  poles := Defect.bijective Function.bijective_id
  zeros := Defect.bijective (LinearEquiv.bijective _)
  order := sub_self 0
  agrees _h l x := ((frame A j).symm.restrict le_rfl l x).symm

/-- A quotient in the `i`-frame giving the `j`-generator on their overlap. -/
def quotient (h : W ≤ (A i).originalOpen)
    (z y : Γ(X, W)) (a b : ℕ) (hz : Defect (times q z) a) (hy : Defect (times q y) b)
    (he : coefficient A (inf_le_left.trans h)
      (inf_le_right : W ⊓ (A j).originalOpen ≤ _) * restrict inf_le_left z =
        restrict inf_le_left y) :
    ((frame A j).symm).Presentation W ((b : ℤ) - a) where
  denominator := times q z
  numerator := ((frame A i).symm.equiv h).toLinearMap.comp (times q y)
  a := a
  b := b
  poles := hz
  zeros := by
    have hu : Defect ((frame A i).symm.equiv h).toLinearMap 0 :=
      Defect.bijective (LinearEquiv.bijective _)
    exact hu.comp hy
  order := rfl
  agrees {T} k l x := by
    apply ((frame A i).equiv (l.trans h)).injective
    rw [← (frame A i).restrict]
    change (frame A i).equiv _ ((frame A j).symm.equiv _
      (restrict l (z * (show Γ(X, W) from x)))) =
      cut (Functions q) l ((frame A i).equiv h
        (((frame A i).equiv h).symm (times q y x)))
    rw [LinearEquiv.apply_symm_apply, ← coefficient_mul]
    have hc := congrArg (restrict (le_inf l k)) he
    have hm (w : Γ(X, W)) : restrict (le_inf l k) (restrict inf_le_left w) = restrict l w :=
      cut_cut (F := Functions q) inf_le_left (le_inf l k) w
    rw [map_mul, coefficient_restrict, hm, hm] at hc
    change _ = restrict l (y * (show Γ(X, W) from x))
    rw [map_mul, map_mul, ← mul_assoc, hc]

/-- The quotient after factoring out the prime element and a unit. -/
def principal (h : W ≤ (A i).originalOpen) (t : Γ(X, W)) (ht : Defect (times q t) 1)
    (a b : ℕ) (u : Γ(X, W)ˣ) (he : coefficient A (inf_le_left.trans h)
      (inf_le_right : W ⊓ (A j).originalOpen ≤ _) * restrict inf_le_left t ^ a =
        restrict inf_le_left ((u : Γ(X, W)) * t ^ b)) :
    ((frame A j).symm).Presentation W ((b : ℤ) - a) := by
  refine quotient A j h (t ^ a) ((u : Γ(X, W)) * t ^ b) a b (times_power q ht a) ?_ ?_
  · have hh := (times_unit q u.isUnit).comp (times_power q ht b)
    have heq : times q ((u : Γ(X, W)) * t ^ b) = (times q u).comp (times q (t ^ b)) :=
      LinearMap.ext fun x => mul_assoc (↑u : Γ(X, W)) _ (show Γ(X, W) from x)
    rw [heq]
    exact hh
  · rw [map_pow]
    exact he

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
