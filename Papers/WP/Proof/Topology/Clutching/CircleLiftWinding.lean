import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

noncomputable section
namespace WP.CircleLift
open Set _root_.Topology
open scoped unitInterval

/-- The canonical real angle lift of an actual based circle loop, starting at angle zero. -/
def angleLift (γ : Path (1 : Circle) 1) : C(I,ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ.toContinuousMap 0 (γ.source.trans Circle.exp_zero.symm)

lemma angleLift_zero (γ : Path (1 : Circle) 1) : angleLift γ 0 = 0 :=
  Circle.isCoveringMap_exp.liftPath_zero _ _ _

lemma angleLift_lifts (γ : Path (1 : Circle) 1) (t : I) : Circle.exp (angleLift γ t) = γ t :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap 0 _) t

lemma angleLift_endpoint (γ : Path (1 : Circle) 1) :
    ∃ n : ℤ, angleLift γ 1 = n * (2 * Real.pi) :=
  Circle.exp_eq_one.mp ((angleLift_lifts γ 1).trans γ.target)

/-- Winding of an actual based circle loop via the endpoint of its real covering lift.
It is not defined from any bundle degree or curvature integral. -/
def winding (γ : Path (1 : Circle) 1) : ℤ := Classical.choose (angleLift_endpoint γ)

lemma angleLift_endpoint_eq (γ : Path (1 : Circle) 1) :
    angleLift γ 1 = winding γ * (2 * Real.pi) := Classical.choose_spec (angleLift_endpoint γ)

lemma winding_eq_of_endpoint (γ : Path (1 : Circle) 1) (n : ℤ)
    (h : angleLift γ 1 = n * (2 * Real.pi)) : winding γ = n := by
  have he : (winding γ : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) :=
    (angleLift_endpoint_eq γ).symm.trans h
  exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) he)

lemma winding_homotopic {γ δ : Path (1 : Circle) 1} (h : γ.Homotopic δ) :
    winding γ = winding δ := by
  have he : angleLift γ 1 = angleLift δ 1 :=
    Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h 0
      (γ.source.trans Circle.exp_zero.symm) (δ.source.trans Circle.exp_zero.symm)
  exact winding_eq_of_endpoint γ (winding δ) (he.trans (angleLift_endpoint_eq δ))

/-- The actual n-turn loop in the unit circle. -/
def turnLoop (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((n : ℝ) * (2 * Real.pi) * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

lemma angleLift_turnLoop (n : ℤ) :
    (angleLift (turnLoop n) : I → ℝ) = fun t : I => (n : ℝ) * (2 * Real.pi) * (t : ℝ) := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
  exact ⟨continuous_const.mul continuous_subtype_val, rfl, by simp⟩

lemma winding_turnLoop (n : ℤ) : winding (turnLoop n) = n := by
  apply winding_eq_of_endpoint
  rw [angleLift_turnLoop]
  simp

lemma turnLoop_inverse (n : ℤ) (t : I) : turnLoop (-n) t = (turnLoop n t)⁻¹ := by
  change Circle.exp ((-n : ℤ) * (2 * Real.pi) * (t : ℝ)) = _
  simp only [Int.cast_neg,neg_mul,Circle.exp_neg]
  rfl

lemma turnLoop_one_coe (t : I) :
    (turnLoop 1 t : ℂ) = circleMap 0 1 (2 * Real.pi * (t : ℝ)) := by
  simp [turnLoop,circleMap,Circle.coe_exp]

lemma turnLoop_zero : turnLoop 0 = Path.refl (1 : Circle) := by
  apply Path.ext
  funext t
  change Circle.exp (((0 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)) = 1
  simp

lemma winding_refl : winding (Path.refl (1 : Circle)) = 0 := by
  rw [←turnLoop_zero,winding_turnLoop]

lemma not_homotopic_refl_of_winding_ne_zero {γ : Path (1 : Circle) 1}
    (h : winding γ ≠ 0) : ¬γ.Homotopic (Path.refl 1) := by
  intro hh
  exact h ((winding_homotopic hh).trans winding_refl)

end WP.CircleLift
