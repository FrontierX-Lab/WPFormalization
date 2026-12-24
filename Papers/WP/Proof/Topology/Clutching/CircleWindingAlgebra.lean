import Papers.WP.Proof.Topology.Clutching.CircleLiftWinding
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

def mulLoop (γ δ : Path (1 : Circle) 1) : Path (1 : Circle) 1 where
  toFun t := γ t * δ t
  continuous_toFun := γ.continuous.mul δ.continuous
  source' := by simp
  target' := by simp

def invLoop (γ : Path (1 : Circle) 1) : Path (1 : Circle) 1 where
  toFun t := (γ t)⁻¹
  continuous_toFun := γ.continuous.inv
  source' := by simp
  target' := by simp

lemma angleLift_mulLoop (γ δ : Path (1 : Circle) 1) :
    (angleLift (mulLoop γ δ) : I → ℝ) = fun t => angleLift γ t + angleLift δ t := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
  refine ⟨(angleLift γ).continuous.add (angleLift δ).continuous, ?_, ?_⟩
  · funext t
    exact (Circle.exp_add _ _).trans (congrArg₂ (· * ·) (angleLift_lifts γ t) (angleLift_lifts δ t))
  · simp [angleLift_zero]

lemma winding_mulLoop (γ δ : Path (1 : Circle) 1) :
    winding (mulLoop γ δ) = winding γ + winding δ := by
  apply winding_eq_of_endpoint
  rw [angleLift_mulLoop]
  change angleLift γ 1 + angleLift δ 1 = _
  rw [angleLift_endpoint_eq,angleLift_endpoint_eq,Int.cast_add,add_mul]

lemma angleLift_invLoop (γ : Path (1 : Circle) 1) :
    (angleLift (invLoop γ) : I → ℝ) = fun t => -angleLift γ t := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
  refine ⟨(angleLift γ).continuous.neg, ?_, ?_⟩
  · funext t
    exact (Circle.exp_neg _).trans (congrArg Inv.inv (angleLift_lifts γ t))
  · simp [angleLift_zero]

lemma winding_invLoop (γ : Path (1 : Circle) 1) : winding (invLoop γ) = -winding γ := by
  apply winding_eq_of_endpoint
  rw [angleLift_invLoop]
  change -angleLift γ 1 = _
  rw [angleLift_endpoint_eq,Int.cast_neg,neg_mul]

/-- A circle-valued function on the actual equator gives a based loop by dividing its value
by its value at the starting point. No choice of argument is used. -/
def normalizedLoop (g : C(Circle,Circle)) : Path (1 : Circle) 1 where
  toFun t := g (turnLoop 1 t) / g 1
  continuous_toFun := by
    have h : Continuous (fun t : I => g (turnLoop 1 t)) :=
      g.continuous.comp (turnLoop 1).continuous
    exact h.div' continuous_const
  source' := by simp
  target' := by simp

lemma normalizedLoop_mul (g h : C(Circle,Circle)) :
    normalizedLoop (g*h) = mulLoop (normalizedLoop g) (normalizedLoop h) := by
  apply Path.ext
  funext t
  change (g (turnLoop 1 t) * h (turnLoop 1 t)) / (g 1 * h 1) =
    (g (turnLoop 1 t) / g 1) * (h (turnLoop 1 t) / h 1)
  exact mul_div_mul_comm _ _ _ _

lemma normalizedLoop_inv (g : C(Circle,Circle)) :
    normalizedLoop g⁻¹ = invLoop (normalizedLoop g) := by
  apply Path.ext
  funext t
  change (g (turnLoop 1 t))⁻¹ / (g 1)⁻¹ = (g (turnLoop 1 t) / g 1)⁻¹
  simp only [inv_div_inv,inv_div]

lemma winding_normalizedLoop_mul (g h : C(Circle,Circle)) :
    winding (normalizedLoop (g*h)) = winding (normalizedLoop g) + winding (normalizedLoop h) := by
  rw [normalizedLoop_mul,winding_mulLoop]

lemma winding_normalizedLoop_inv (g : C(Circle,Circle)) :
    winding (normalizedLoop g⁻¹) = -winding (normalizedLoop g) := by
  rw [normalizedLoop_inv,winding_invLoop]

end WP.CircleLift
