import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.All

/-! The literal actual BC nonobtuse-side test under the local cyclic
lambda transformation. This is a local geometric bridge, not a full
global vertex/side-incidence or cut-cell transport assumption. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def sideQuadratic (L : LambdaTriple) (j : Fin 3) : ℝ :=
  L (j+1)^2 + L (j+2)^2 - L j^2

def cycleTriple (L : LambdaTriple) : LambdaTriple := fun j => L (j+1)

theorem sideQuadratic_scale (s : ℝ) (L : LambdaTriple) (j : Fin 3) :
    sideQuadratic (scaleTriple s L) j = s^2 * sideQuadratic L j := by
  dsimp [sideQuadratic,scaleTriple]
  ring

theorem sideQuadratic_cycle (L : LambdaTriple) (j : Fin 3) :
    sideQuadratic (cycleTriple L) j = sideQuadratic L (j+1) := by
  dsimp [sideQuadratic,cycleTriple]
  rw [add_right_comm j 2 1]

def headNonobtuse (ab : ℝ × ℝ) (j : Fin 3) : Prop := 0 ≤ sideQuadratic (headLambdas ab) j

theorem actual_NonobtuseHalf_head (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab) (j : Fin 3) :
    NonobtuseHalf c v j ↔ headNonobtuse ab j := by
  have hEq : vertexLambdas c v = scaleTriple (incomingLambda c v) (headLambdas ab) :=
    funext (actual_vertexLambdas_head c v ab hv)
  have hpos : 0 < (incomingLambda c v)^2 := by
    apply sq_pos_of_pos
    exact Real.exp_pos _
  unfold NonobtuseHalf
  rw [hv]
  change (0 ≤ sideQuadratic (vertexLambdas c v) j) ↔ _
  rw [hEq,sideQuadratic_scale]
  exact mul_nonneg_iff_of_pos_left hpos

theorem rotateAngles_Nonobtuse_cycle (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) (j : Fin 3) :
    headNonobtuse (rotateAngles ab) j ↔ headNonobtuse ab (j+1) := by
  rcases hab with ⟨ha,hb,hs⟩
  have hA : Real.sin ab.1 ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha (by linarith))
  have hS : Real.sin (ab.1+ab.2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) hs)
  have hL : headLambdas ab 1 ≠ 0 := by
    change Real.sin ab.1 / Real.sin (ab.1+ab.2) ≠ 0
    exact div_ne_zero hA hS
  have hEq : headLambdas (rotateAngles ab) =
      scaleTriple (headLambdas ab 1)⁻¹ (cycleTriple (headLambdas ab)) := by
    funext k
    rw [rotateAngles_lambda_cycle ab ⟨ha,hb,hs⟩]
    dsimp [scaleTriple,cycleTriple]
    rw [div_eq_mul_inv,mul_comm]
  unfold headNonobtuse
  rw [hEq,sideQuadratic_scale,sideQuadratic_cycle]
  exact mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero (inv_ne_zero hL))

end WP.V5.Brownian.BC.CyclicReroot
