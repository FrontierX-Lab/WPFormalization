import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.Triangle
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! The actual determinant-one Mobius rotation z |-> (z-1)/z of the fixed
0,1,infinity triangle. Isometry and area use Mathlib's SAME H2 metric and
Poincare volume; no geometry decoder or free measure is supplied. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry

def triangleCycleMatrix : SL(2,ℝ) := ⟨!![1,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
def planeTriangleCycle (z : ℍ) : ℍ := triangleCycleMatrix • z

theorem coe_planeTriangleCycle (z : ℍ) : (planeTriangleCycle z : ℂ) = ((z : ℂ)-1)/(z : ℂ) := by
  rw [planeTriangleCycle,UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [triangleCycleMatrix,sub_eq_add_neg]

theorem planeTriangleCycle_re (z : ℍ) :
    (planeTriangleCycle z).re = (Complex.normSq (z : ℂ)-z.re)/Complex.normSq (z : ℂ) := by
  change ((planeTriangleCycle z : ℂ)).re = _
  rw [coe_planeTriangleCycle,Complex.div_re]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,Complex.normSq_apply]
  ring

theorem planeTriangleCycle_im (z : ℍ) :
    (planeTriangleCycle z).im = z.im/Complex.normSq (z : ℂ) := by
  change ((planeTriangleCycle z : ℂ)).im = _
  rw [coe_planeTriangleCycle,Complex.div_im]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  ring

theorem planeTriangleCycle_normSq (z : ℍ) :
    Complex.normSq (planeTriangleCycle z : ℂ) =
      (Complex.normSq (z : ℂ)-2*z.re+1)/Complex.normSq (z : ℂ) := by
  rw [coe_planeTriangleCycle,Complex.normSq_div]
  congr 1
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,
    Complex.one_im,sub_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  ring

theorem planeTriangleCycle_thrice (z : ℍ) :
    planeTriangleCycle (planeTriangleCycle (planeTriangleCycle z))=z := by
  apply UpperHalfPlane.ext
  rw [coe_planeTriangleCycle,coe_planeTriangleCycle,coe_planeTriangleCycle]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hz1 : (z : ℂ)-1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.one_im,Complex.zero_im,sub_zero,UpperHalfPlane.coe_im] at hi
    exact (ne_of_gt z.im_pos) hi
  field_simp
  ring

theorem planeTriangleCycle_isometry : Isometry planeTriangleCycle :=
  isometry_smul ℍ triangleCycleMatrix

theorem planeTriangleCycle_measurePreserving : MeasurePreserving planeTriangleCycle volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ triangleCycleMatrix) volume

end WP.V5.Brownian.BC.CyclicReroot
