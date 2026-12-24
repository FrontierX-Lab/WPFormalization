import Papers.WP.Proof.HigherOrder.V5ActualMarkedRealAnalytic
import Papers.WP.Proof.Analysis.ParameterInverse
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter Asymptotics
open scoped Topology

lemma real_euler_analyticAt {f:ℝ→ℝ} {x:ℝ} (hf:AnalyticAt ℝ f x) :
    AnalyticAt ℝ (euler f) x := analyticAt_id.mul hf.deriv

lemma iterated_real_euler_analyticAt {f:ℝ→ℝ} {x:ℝ} (hf:AnalyticAt ℝ f x) (q:ℕ) :
    AnalyticAt ℝ ((euler^[q]) f) x := by
  induction q with
  | zero => exact hf
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact real_euler_analyticAt ih

lemma actual_marked_cusp_coefficient_origin_analytic (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) (s:ℕ) :
    AnalyticAt ℝ (fun x=>markedCoefficient P p s (inverseY x)) 0 := by
  have hi := WP.Analysis.inverseY_analyticAt_interior 0
    ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  have hL := actual_marked_coefficient_real_analytic P p hp s 0 ⟨le_rfl,y₀_pos⟩
  exact hL.comp_of_eq hi WP.Analysis.inverseY_zero_value

lemma actual_marked_euler_origin_bounded (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) (s q:ℕ) :
    ((euler^[q]) (fun x=>markedCoefficient P p s (inverseY x))) =O[𝓝 (0:ℝ)] (fun _=> (1:ℝ)) := by
  exact (iterated_real_euler_analyticAt
    (actual_marked_cusp_coefficient_origin_analytic P p hp s) q).continuousAt.tendsto.isBigO_one ℝ

lemma euler_iterated_one (q:ℕ) (hq:1 ≤ q) :
    ((euler^[q]) (fun _ : ℝ=>(1:ℝ)))=fun _=>0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have he:euler (fun _ : ℝ=>(1:ℝ))=fun _=>0 := by funext x;simp [euler]
  rw [Function.iterate_succ_apply,he]
  clear hq
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih];funext x;simp [euler]
end WP.HigherOrder.V5
