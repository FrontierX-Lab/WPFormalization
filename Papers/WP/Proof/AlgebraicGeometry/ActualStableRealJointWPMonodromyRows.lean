import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorMatrix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPIntrinsicGradient
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBranch

/-! Complex rows distinguish PSL frames up to their common sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

def complexRow (A : SL₂) (i : Fin 2) : ℂ := ⟨A i 1, A i 0⟩

theorem complexRow_mul (A B : SL₂) (i : Fin 2) :
    complexRow (A * B) i =
      (A i 0 : ℂ) * complexRow B 0 + (A i 1 : ℂ) * complexRow B 1 := by
  apply Complex.ext <;>
    simp [complexRow, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem complexRow_inj {A B : SL₂} (h : ∀ i, complexRow A i = complexRow B i) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases j
  · exact congrArg Complex.im (h i)
  exact congrArg Complex.re (h i)

theorem complexRow_sign {A B : SL₂} {z : ℂ}
    (ha : complexRow A 0 = z * complexRow A 1)
    (hb : complexRow B 0 = z * complexRow B 1)
    (he : complexRow A 1 ^ 2 = complexRow B 1 ^ 2) : proj A = proj B := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · apply congrArg proj
    apply complexRow_inj
    intro i
    fin_cases i
    · exact ha.trans ((congrArg (z * ·) h).trans hb.symm)
    exact h
  have hh (i : Fin 2) : complexRow (-B) i = -complexRow B i := by
    apply Complex.ext <;> simp [complexRow]
  refine Eq.trans (b := proj (-B)) ?_ (projective_class_neg_eq B)
  apply congrArg proj
  apply complexRow_inj
  intro i
  rw [hh]
  fin_cases i
  · change complexRow A 0 = -complexRow B 0
    rw [ha, hb, h, mul_neg]
  exact h


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
