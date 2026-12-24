import Papers.WP.Proof.Analysis.Cohomology.TotalForms
import Papers.WP.Proof.Analysis.Cohomology.ExteriorCoefficients

/-! Faithful evaluation of actual forms on the real basis `(1,I)`.
This map proves the ring laws for the genuine geometric products. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham ExteriorCoefficients

/-- All coefficients in both actual charts, with the real orientation `(1,I)`. -/
def evaluate (a : TotalForm) : Bool → ℂ → Coeff2 ℂ := fun i z =>
  Coeff2.mk (scalarCoefficient (a.1.val i) z)
    ((a.2.1.val i).val z (fun _ => 1))
    ((a.2.1.val i).val z (fun _ => Complex.I))
    ((a.2.2.val i).val z ![1, Complex.I])

theorem evaluate_injective : Function.Injective evaluate := by
  intro a b h
  have he := fun i z => congrFun (congrFun h i) z
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    exact zeroForm_ext_value _ _ (congrArg Coeff2.scalar (he i z))
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      funext z
      exact oneForm_ext_basis _ _ (congrArg Coeff2.x (he i z)) (congrArg Coeff2.y (he i z))
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      funext z
      exact twoForm_ext_basis _ _ (congrArg Coeff2.xy (he i z))

@[simp] theorem evaluate_zero : evaluate 0 = 0 := rfl
@[simp] theorem evaluate_one : evaluate 1 = 1 := rfl
@[simp] theorem evaluate_add (a b : TotalForm) : evaluate (a + b) = evaluate a + evaluate b := rfl
@[simp] theorem evaluate_neg (a : TotalForm) : evaluate (-a) = -evaluate a := rfl
@[simp] theorem evaluate_sub (a b : TotalForm) : evaluate (a - b) = evaluate a - evaluate b := rfl
@[simp] theorem evaluate_real_smul (r : ℝ) (a : TotalForm) :
    evaluate (r • a) = r • evaluate a := rfl

@[simp] theorem evaluate_mul (a b : TotalForm) : evaluate (a * b) = evaluate a * evaluate b := by
  funext i z
  change evaluate (totalMul a b) i z = evaluate a i z * evaluate b i z
  apply Coeff2.ext <;>
    simp [evaluate, totalMul, scalarProduct, localScalarProduct, scalarCoefficient,
      zeroValue, wedgeOne, localOneWedge, oneWedge_apply, smul_eq_mul] <;> ring

def evaluateAddHom : TotalForm →+ (Bool → ℂ → Coeff2 ℂ) where
  toFun := evaluate
  map_zero' := evaluate_zero
  map_add' := evaluate_add

theorem evaluate_nsmul (n : ℕ) (a : TotalForm) : evaluate (n • a) = n • evaluate a :=
  map_nsmul evaluateAddHom n a

theorem evaluate_zsmul (n : ℤ) (a : TotalForm) : evaluate (n • a) = n • evaluate a :=
  map_zsmul evaluateAddHom n a

theorem evaluate_pow (a : TotalForm) (n : ℕ) : evaluate (a ^ n) = evaluate a ^ n := by
  induction n with
  | zero => exact evaluate_one
  | succ n ih =>
    change evaluate (a ^ n * a) = _
    rw [evaluate_mul, ih, pow_succ]

theorem evaluate_natCast (n : ℕ) : evaluate (n : TotalForm) = n := by
  funext i z
  change Coeff2.mk (n : ℂ) 0 0 0 = (n : Coeff2 ℂ)
  apply Coeff2.ext <;> simp [Coeff2.scalar, Coeff2.x, Coeff2.y, Coeff2.xy]

theorem evaluate_intCast (n : ℤ) : evaluate (n : TotalForm) = n := by
  funext i z
  change Coeff2.mk (n : ℂ) 0 0 0 = (n : Coeff2 ℂ)
  apply Coeff2.ext <;> simp [Coeff2.scalar, Coeff2.x, Coeff2.y, Coeff2.xy]

end WP.Geometry.ProjectiveWedge
