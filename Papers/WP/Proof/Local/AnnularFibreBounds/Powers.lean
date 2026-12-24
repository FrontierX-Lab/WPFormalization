import Papers.WP.Proof.Local.UniversalCyclicModels.ModelFibres
import Papers.WP.Proof.Geometry.CyclicCoordinateArea
import Papers.WP.Proof.Geometry.HoroballStripArea

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CyclicModels
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCusps

lemma unipotent_power_coordinate (n : ℤ) (z : ℍ) :
    ((projectSL (unipotent 1))^n • z).re=z.re+(n:ℝ) := by
  rw [←map_zpow]
  change (unipotent 1^n • z).re=_
  rw [zpow_horizontal_action _ 1 (unipotent_smul 1)]
  simp only [UpperHalfPlane.vadd_re,mul_one,add_comm]

lemma diagonal_power_coordinate (L : ℝ) (n : ℤ) (z : ℍ) :
    planeCoordinates ((projectSL (diagonal L))^n • z)=
      ((planeCoordinates z).1,(planeCoordinates z).2+(n:ℝ)*L) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n:ℤ) 1,zpow_one_add,mul_smul]
    change planeCoordinates (diagonal L • ((projectSL (diagonal L))^(n:ℤ) • z))=_
    rw [planeCoordinates_diagonal,ih]
    apply Prod.ext
    · rfl
    · simp only [Int.cast_add,Int.cast_one]
      ring
  | pred n ih =>
    have he:=planeCoordinates_diagonal L ((projectSL (diagonal L))^(-(n:ℤ)-1) • z)
    change planeCoordinates (projectSL (diagonal L) • ((projectSL (diagonal L))^(-(n:ℤ)-1) • z))=_ at he
    rw [←mul_smul,←zpow_one_add,show 1+(-(n:ℤ)-1)=-(n:ℤ) by omega,ih] at he
    apply Prod.ext
    · exact (congrArg Prod.fst he).symm
    · have hy:=congrArg Prod.snd he
      simp only [Int.cast_neg,Int.cast_natCast] at hy
      simp only [Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
      linarith

end WP.V5.Stage1.AnnularBound
