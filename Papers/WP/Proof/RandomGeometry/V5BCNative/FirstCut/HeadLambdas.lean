import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.TreeIncidence

noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
theorem sin_sum_cosine_law (a b : ℝ) :
    Real.sin a ^ 2 + Real.sin b ^ 2 - Real.sin (a+b) ^ 2 =
      -2 * Real.sin a * Real.sin b * Real.cos (a+b) := by
  rw [Real.sin_add,Real.cos_add]
  linear_combination -(Real.sin a)^2 * Real.sin_sq_add_cos_sq b -
    (Real.sin b)^2 * Real.sin_sq_add_cos_sq a

open WP.V5.Brownian.BC.Geometry
def headLambdas (ab : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j=0 then 1 else if j=1 then Real.sin ab.1 / Real.sin (ab.1+ab.2)
    else Real.sin ab.2 / Real.sin (ab.1+ab.2)

theorem actual_vertexLambdas_head (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab) (j : Fin 3) :
    vertexLambdas c v j = incomingLambda c v * headLambdas ab j := by
  fin_cases j <;> simp [vertexLambdas,hv,headLambdas] <;> ring

end WP.V5.Brownian.BC.CyclicReroot
