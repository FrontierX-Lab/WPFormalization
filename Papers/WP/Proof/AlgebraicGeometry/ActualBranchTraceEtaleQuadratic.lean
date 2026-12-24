import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceQuadratic

/-! The trace of an endomorphism averaged over a formally unramified algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    {x y : B} {s d : R}
    (hs : algebraMap R B s = x + y) (hd : algebraMap R B d = x * y)
    (h : ∀ a, algebraMap A B a ∈ Submodule.span R ({1, x} : Set B))

omit [Algebra R A] [IsScalarTower R A B] in
include hs hd h in
theorem quadratic_linear (f : Dual R B) (a : A) (b : B) :
    quadratic f x y (a • b) = a • quadratic f x y b := by
  rw [Algebra.smul_def,Algebra.smul_def]
  have ha := h a
  generalize algebraMap A B a = u at ha ⊢
  induction ha using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · rw [one_mul,one_mul]
    obtain rfl : z = x := hz
    exact quadratic_mul f _ _ hs hd b
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add u v _ _ hu hv => rw [add_mul,map_add,hu,hv,add_mul]
  | smul r z _ hz => rw [smul_mul_assoc,map_smul,hz,smul_mul_assoc]

include hs hd h in
theorem quadratic_clears [Free R B] [Module.Finite R B]
    [Algebra.FormallyUnramified A B] : Clears R (x - y) := by
  let _ : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  intro f
  let φ : B →ₗ[A] B := {
    toFun := quadratic f x y
    map_add' := map_add _
    map_smul' := quadratic_linear hs hd h f
  }
  obtain ⟨w,hw⟩ := averaged_trace R φ
  exact ⟨w,fun b => (hw b).trans (quadratic_trace f x y b)⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
