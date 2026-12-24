import Papers.WP.Proof.Local.WeilPetersson.LabelledCusps
import Papers.WP.Proof.Geometry.ParabolicCylinder
import Papers.WP.Proof.Geometry.DisjointParabolicCusps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.UniformCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)

lemma generator_peripheral (j:Fin C.atlas.count):
    C.lift.equivalence (C.atlas.generator j)=C.peripheral.generator (C.labels.symm j) := by
  apply Subtype.ext
  simpa only [C.labels.apply_symm_apply] using (C.generator_eq (C.labels.symm j)).symm

/-- Actual source labels imply primitivity of their SAME actual SL cusp
generators. It is proved, not added as a new chart or regularization field. -/
lemma generator_primitive (j:Fin C.atlas.count):
    C.atlas.generator j≠1 ∧∀eta:C.lift.group,∀k:ℕ,2≤k→eta^k≠C.atlas.generator j := by
  have hp:=C.peripheral.primitive (C.labels.symm j)
  constructor
  · intro hz
    apply hp.1
    rw [←generator_peripheral C j,hz,map_one]
  · intro eta k hk he
    apply hp.2 (C.lift.equivalence eta) k hk
    rw [←generator_peripheral C j,←map_pow,he]

lemma generator_signed_frame (j:Fin C.atlas.count):
    inFrame (C.atlas.scaling j) (C.atlas.generator j)=unipotent 1 ∨
      inFrame (C.atlas.scaling j) (C.atlas.generator j)=-unipotent 1 := by
  have hm:Cusps.minusIdentity*parabolicA 1=-unipotent 1:=by
    apply Subtype.ext
    change (!![-1,0;0,-1]:Matrix (Fin 2) (Fin 2) ℝ)*!![1,1;0,1]= -!![1,1;0,1]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have hp:parabolicA 1=unipotent 1:=rfl
  cases h:C.atlas.positiveSign j
  · right
    simp [inFrame,C.atlas.conjugacy j,h,hm,mul_assoc]
  · left
    simp [inFrame,C.atlas.conjugacy j,h,hp,mul_assoc]

lemma generator_abs_trace (j:Fin C.atlas.count):
    |Matrix.trace (C.atlas.generator j:C.lift.group).val.val|=2 := by
  have h:=signed_unipotent_abs_trace
    (inFrame (C.atlas.scaling j) (C.atlas.generator j)) 1 (generator_signed_frame C j)
  simpa only [trace_inFrame] using h

end WP.V5.Spectral.UniformCusps
