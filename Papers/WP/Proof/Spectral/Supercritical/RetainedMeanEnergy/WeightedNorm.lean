import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Stage1.RetainedMeanEnergy

/-- The source edge-energy Minkowski step with genuine finite complex
weighted Euclidean vectors. -/
theorem finite_weighted_minkowski {I : Type*} [Fintype I]
    (k : I → ℝ) (hk : ∀i,0≤k i) (x y : I → ℂ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hx : (∑i,k i*‖x i‖^2)≤A) (hy : (∑i,k i*‖y i‖^2)≤B) :
    (∑i,k i*‖x i+y i‖^2)≤(Real.sqrt A+Real.sqrt B)^2 := by
  let v : (I → ℂ) → EuclideanSpace ℂ I:=fun z=>WithLp.toLp 2 (fun i=>Real.sqrt (k i) • z i)
  have hn (z : I → ℂ) : ‖v z‖^2=∑i,k i*‖z i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hk i)]
  have ha : v (fun i=>x i+y i)=v x+v y := by
    apply PiLp.ext
    intro i
    change Real.sqrt (k i) • (x i+y i)=Real.sqrt (k i) • x i+Real.sqrt (k i) • y i
    exact smul_add _ _ _
  have hx' : ‖v x‖≤Real.sqrt A := (Real.le_sqrt (norm_nonneg _) hA).2 ((hn x).trans_le hx)
  have hy' : ‖v y‖≤Real.sqrt B := (Real.le_sqrt (norm_nonneg _) hB).2 ((hn y).trans_le hy)
  have ht : ‖v (fun i=>x i+y i)‖≤Real.sqrt A+Real.sqrt B := by
    rw [ha]
    exact (norm_add_le _ _).trans (add_le_add hx' hy')
  rw [←hn]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 ht

lemma norm_sub_sq_two (x y : ℂ) : ‖x-y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  have hh := (sq_le_sq₀ (norm_nonneg (x-y)) (add_nonneg (norm_nonneg x) (norm_nonneg y))).2 (norm_sub_le x y)
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

end WP.V5.Stage1.RetainedMeanEnergy
