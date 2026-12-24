import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Literal displacement-series comparisons. The multiplicative loss is
proved from the metric triangle inequality, not supplied as a model bound. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ConjugateExponentProof

lemma displacement_change_bound {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (hf : Isometry f) (x y : X) :
    |dist x (f x)-dist y (f y)| ≤ 2*dist x y := by
  have h:=dist_dist_dist_le x (f x) y (f y)
  rw [Real.dist_eq,hf.dist_eq] at h
  linarith

lemma displacement_exp_le {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (hf : Isometry f) (x y : X) (z : ℝ) :
    Real.exp (-z*dist x (f x)) ≤
      Real.exp (|z| *(2*dist x y))*Real.exp (-z*dist y (f y)) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd:=displacement_change_bound f hf x y
  have hmul : |(-z)*(dist x (f x)-dist y (f y))| ≤ |z| *(2*dist x y) := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg z)
  have hle:=le_trans (le_abs_self ((-z)*(dist x (f x)-dist y (f y)))) hmul
  linarith

/-- The SAME indexed actual isometries and every REAL exponent. -/
theorem summable_displacement_basepoint_iff {X ι : Type*} [PseudoMetricSpace X]
    (f : ι → X → X) (hf : ∀ i, Isometry (f i)) (x y : X) (z : ℝ) :
    Summable (fun i => Real.exp (-z*dist x (f i x))) ↔
      Summable (fun i => Real.exp (-z*dist y (f i y))) := by
  have step : ∀ a b : X,
      Summable (fun i => Real.exp (-z*dist b (f i b))) →
        Summable (fun i => Real.exp (-z*dist a (f i a))) := by
    intro a b h
    exact (h.mul_left (Real.exp (|z| *(2*dist a b)))).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) (fun i => displacement_exp_le (f i) (hf i) a b z)
  exact ⟨step y x,step x y⟩

end WP.V5.Spectral.ConjugateExponentProof
