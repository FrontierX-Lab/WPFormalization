import Papers.WP.Proof.Analysis.Cohomology.Evaluation
import Mathlib.Algebra.Ring.InjSurj

/-! Ring structure of actual global projective forms. Faithful coefficient
evaluation proves its laws without changing the geometric multiplication. -/
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ExteriorCoefficients

instance : Ring TotalForm := evaluate_injective.ring evaluate
  evaluate_zero evaluate_one evaluate_add evaluate_mul evaluate_neg evaluate_sub
  evaluate_nsmul evaluate_zsmul evaluate_pow evaluate_natCast evaluate_intCast

instance : Algebra ℝ TotalForm := Algebra.ofModule
  (fun r a b => evaluate_injective (by simp))
  (fun r a b => evaluate_injective (by simp))

/-- The genuine parity of differential forms, fixing degrees zero and two. -/
def parityEquiv : TotalForm ≃ₐ[ℝ] TotalForm where
  toFun := totalParity
  invFun := totalParity
  left_inv := totalParity_involutive
  right_inv := totalParity_involutive
  map_add' a b := by
    change (a.1 + b.1, -(a.2.1 + b.2.1), a.2.2 + b.2.2) = _
    rw [neg_add]
    rfl
  map_mul' a b := by
    apply evaluate_injective
    have he : ∀ a : TotalForm, evaluate (totalParity a) =
        fun i z => Coeff2.parity (evaluate a i z) := fun _ => rfl
    simp only [evaluate_mul, he]
    funext i z
    exact map_mul (Coeff2.parity (R := ℂ)) _ _
  commutes' r := by
    change totalParity (r • (1 : TotalForm)) = r • 1
    change (r • constantFunction 1, -(r • (0 : ProjectiveDeRham.atlasForms 1)),
      r • (0 : ProjectiveDeRham.atlasForms 2)) = (r • constantFunction 1, r • 0, r • 0)
    simp only [smul_zero, neg_zero]

@[simp] theorem parityEquiv_apply (a : TotalForm) : parityEquiv a = totalParity a := rfl

theorem total_even_central (a b : TotalForm) (ha : parityEquiv a = a) : a * b = b * a := by
  apply evaluate_injective
  rw [evaluate_mul, evaluate_mul]
  funext i z
  apply Coeff2.mul_comm_of_parity_fixed
  exact congrFun (congrFun (congrArg evaluate ha) i) z

end WP.Geometry.ProjectiveWedge
