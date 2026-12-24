import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeCanonical
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeOrder
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange

/-! The linear defect of a power of an actual local parameter equals its exponent. -/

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

variable {W : X.Opens} (q : X ⟶ Spec (CommRingCat.of K))

/-- Multiplication by a regular function, as a map over the base field. -/
def times (z : Γ(X, W)) : Sec (Functions q) W →ₗ[K] Sec (Functions q) W where
  toFun x := (z * (show Γ(X, W) from x) : Γ(X, W))
  map_add' x y := mul_add z _ _
  map_smul' a x := by
    rw [RingHom.id_apply, function_smul, function_smul]
    exact mul_left_comm z (affineGroundConstants q W a) (show Γ(X, W) from x)

theorem times_unit {z : Γ(X, W)} (h : IsUnit z) : Defect (times q z) 0 :=
  Defect.bijective (show Function.Bijective (z * ·) from
    IsUnit.isUnit_iff_mulLeft_bijective.mp h)

theorem times_parameter [IsIntegral X] [Nonempty W]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (hw : ⊤ ≤ s ⁻¹ᵁ W) (t : Γ(X, W)) (ht : t ≠ 0)
    (he : RingHom.ker (actualMarkedOpenEvaluation s W hw) = Ideal.span {t}) :
    Defect (times q t) 1 := by
  let e := actualMarkedOpenEvaluation s W hw
  let p : Sec (Functions q) W →ₗ[K] K :=
    { toFun := fun x => e x
      map_add' := map_add e
      map_smul' := by
        intro a x
        rw [function_smul, map_mul]
        exact congrArg (fun y => y * e x) (actualMarkedOpenEvaluation_ground q s hs W hw a) }
  apply Defect.evaluation _ p
  · exact fun a => ⟨affineGroundConstants q W a, actualMarkedOpenEvaluation_ground q s hs W hw a⟩
  · ext x
    suffices ∀ z : Γ(X, W), (∃ y : Γ(X, W), t * y = z) ↔ z ∈ RingHom.ker e from this x
    intro z
    rw [he, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  · exact fun x y h => mul_left_cancel₀ (a := t) (b := show Γ(X, W) from x)
      (c := show Γ(X, W) from y) ht h

theorem times_power {t : Γ(X, W)} (h : Defect (times q t) 1) (n : ℕ) :
    Defect (times q (t ^ n)) n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact times_unit q isUnit_one
  | succ n ih =>
    have he : times q (t ^ (n + 1)) = (times q t).comp (times q (t ^ n)) := by
      ext x
      change t ^ (n + 1) * (show Γ(X, W) from x) = t * (t ^ n * (show Γ(X, W) from x))
      rw [pow_succ', mul_assoc]
    rw [he]
    exact h.comp ih

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
