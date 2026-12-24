import Papers.WP.Proof.Geometry.V5PointedMeasured

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal Classical
namespace WP.V5.MeasuredGeometry.ProperGluing
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def ballMap (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ)) (x : X) : Y :=
  if hx : x ∈ closedBall x0 (r : ℝ) then (e ⟨x,hx⟩).val else y0

 theorem ballMap_apply (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (x : X) (hx : x ∈ closedBall x0 (r : ℝ)) : ballMap x0 y0 r e x = (e ⟨x,hx⟩).val := by
  simp [ballMap, hx]

 theorem ballMap_dist (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (x x' : X) (hx : x ∈ closedBall x0 (r : ℝ)) (hx' : x' ∈ closedBall x0 (r : ℝ)) :
    dist (ballMap x0 y0 r e x) (ballMap x0 y0 r e x') = dist x x' := by
  rw [ballMap_apply x0 y0 r e x hx, ballMap_apply x0 y0 r e x' hx']
  exact e.dist_eq ⟨x,hx⟩ ⟨x',hx'⟩

 theorem ballMap_root (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (he : e ⟨x0, mem_closedBall_self r.property⟩ = ⟨y0,mem_closedBall_self r.property⟩) :
    ballMap x0 y0 r e x0 = y0 := by
  rw [ballMap_apply x0 y0 r e x0 (mem_closedBall_self r.property)]
  exact congrArg Subtype.val he

 theorem ballMap_bound (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (he : e ⟨x0, mem_closedBall_self r.property⟩ = ⟨y0,mem_closedBall_self r.property⟩)
    (x : X) : dist (ballMap x0 y0 r e x) y0 ≤ dist x x0 := by
  by_cases hx : x ∈ closedBall x0 (r : ℝ)
  · calc
      dist (ballMap x0 y0 r e x) y0 =
          dist (ballMap x0 y0 r e x) (ballMap x0 y0 r e x0) :=
        congrArg (dist (ballMap x0 y0 r e x)) (ballMap_root x0 y0 r e he).symm
      _ = dist x x0 := ballMap_dist x0 y0 r e x x0 hx (mem_closedBall_self r.property)
      _ ≤ _ := le_rfl
  · simp [ballMap, hx]

 theorem ballMap_inverse (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (x : X) (hx : x ∈ closedBall x0 (r : ℝ)) :
    ballMap y0 x0 r e.symm (ballMap x0 y0 r e x) = x := by
  rw [ballMap_apply x0 y0 r e x hx,
    ballMap_apply y0 x0 r e.symm (e ⟨x,hx⟩).val (e ⟨x,hx⟩).property]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

end WP.V5.MeasuredGeometry.ProperGluing
