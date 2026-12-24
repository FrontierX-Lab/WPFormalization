import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceTransfer

/-! The trace of an endomorphism averaged over a formally unramified algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (f : Dual R B) (x y : B)

def quadratic : B →ₗ[R] B :=
  f.smulRight x - (f.comp (LinearMap.mulLeft R y)).smulRight 1

theorem quadratic_apply (b : B) : quadratic f x y b = f b • x - f (y * b) • (1 : B) := rfl

theorem quadratic_mul {s d : R} (hs : algebraMap R B s = x + y)
    (hd : algebraMap R B d = x * y) (b : B) :
    quadratic f x y (x * b) = x * quadratic f x y b := by
  have hx : f (x * b) = s * f b - f (y * b) := by
    rw [eq_sub_iff_add_eq, ← map_add, ← add_mul, ← hs, ← Algebra.smul_def, map_smul,
      smul_eq_mul]
  have hy : f (y * (x * b)) = d * f b := by
    rw [← mul_assoc, mul_comm y x, ← hd, ← Algebra.smul_def,map_smul,smul_eq_mul]
  rw [quadratic_apply,quadratic_apply,hx,hy]
  simp only [Algebra.smul_def,map_sub,map_mul,hs,hd]
  ring

theorem quadratic_trace [Module.Finite R B] [Free R B] (b : B) :
    LinearMap.trace R B ((quadratic f x y).comp (LinearMap.mulLeft R b)) =
      f ((x - y) * b) := by
  have he : (quadratic f x y).comp (LinearMap.mulLeft R b) =
      (f.comp (LinearMap.mulLeft R b)).smulRight x -
        (f.comp (LinearMap.mulLeft R (y * b))).smulRight 1 := by
    ext z
    change f (b * z) • x - f (y * (b * z)) • (1 : B) =
      f (b * z) • x - f (y * b * z) • (1 : B)
    rw [mul_assoc]
  rw [he,map_sub,LinearMap.trace_smulRight,LinearMap.trace_smulRight,
    LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply,mul_one,mul_comm b x,sub_mul,map_sub]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
