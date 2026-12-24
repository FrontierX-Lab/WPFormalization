import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.SideAction

/-! Exact coordinate continuation forced by the original BC edge_match. The
centre sum remains the actual two endpoint sideCentre values. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Local WP.V5.Brownian.BC.Geometry

def seamMap (j k : Fin 3) (c : ℝ) : PSL2 :=
  sideFrame k * reversal c * (sideFrame j)⁻¹

def developingStep (j k : Fin 3) (c : ℝ) : PSL2 := (seamMap j k c)⁻¹

@[fun_prop] theorem continuous_seamMap (j k : Fin 3) : Continuous (seamMap j k) := by
  exact (continuous_const.mul continuous_reversal).mul continuous_const

@[fun_prop] theorem continuous_developingStep (j k : Fin 3) :
    Continuous (developingStep j k) := (continuous_seamMap j k).inv

theorem seamMap_smul (j k : Fin 3) (c t : ℝ) :
    seamMap j k c • sidePoint j t = sidePoint k (c-t) := by
  rw [seamMap,mul_smul,mul_smul,←sideFrame_smul j t,inv_smul_smul,
    reversal_smul,sideFrame_smul]

theorem sidePoint_injective (j : Fin 3) : Function.Injective (sidePoint j) := by
  intro s t he
  have he' : sidePoint 2 s = sidePoint 2 t := by
    apply (MulAction.injective (sideFrame j))
    change sideFrame j • sidePoint 2 s = sideFrame j • sidePoint 2 t
    rwa [sideFrame_smul,sideFrame_smul]
  have him := congrArg UpperHalfPlane.im he'
  have hr : -s = -t := Real.exp_injective (by simpa [sidePoint] using him)
  linarith

theorem chart_step {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) (j k : Fin 3) (h : AdjacentSides c v j w k) :
    D.chart w = D.chart v * developingStep j k
      (vertexCentre c v j + vertexCentre c w k) := by
  have he : D.chart v = D.chart w * seamMap j k
      (vertexCentre c v j + vertexCentre c w k) := by
    apply psl_eq_of_agree_two _ _ (sidePoint j 0) (sidePoint j 1)
      (fun h => zero_ne_one (sidePoint_injective j h))
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 0 h
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 1 h
  rw [he,developingStep]
  group

end WP.V5.Brownian.BC.SideDevelopment
