import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMaurerTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePairProduct

/-! The sum of ordered matrix products over all comparison paths. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

namespace Chain

variable {S A : Type} [Ring A] (f : S → S → A)

def path {n : ℕ} (a : Fin (n + 1) → S) : A :=
  (List.ofFn fun i : Fin n => f (a i.castSucc) (a i.succ)).prod

def tail {n : ℕ} (x : S) (a : Fin n → S) : A :=
  path f (Fin.cons (α := fun _ => S) x a)

theorem tail_step {n : ℕ} (x y : S) (a : Fin n → S) :
    tail f x (Fin.cons (α := fun _ => S) y a) = f x y * tail f y a := by
  unfold tail path
  rw [List.ofFn_succ,List.prod_cons]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc]

variable [Fintype S] (K : A) (hf : ∀ a, ∑ b, f a b = K)

include hf in
theorem sum_tail (n : ℕ) (x : S) : ∑ a : Fin n → S, tail f x a = K ^ n := by
  induction n generalizing x with
  | zero => simp [tail,path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => S)).sum_comp (tail f x),
      Fintype.sum_prod_type,pow_succ',← hf x,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hf x,← ih y,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => tail_step f x y a

include hf in
theorem sum_path [Module ℝ A] (n : ℕ) (ρ : S → ℝ) (hρ : ∑ a, ρ a = 1) :
    ∑ a : Fin (n + 1) → S, ρ (a 0) • path f a = K ^ n := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => S)).sum_comp
    (fun a => ρ (a 0) • path f a),Fintype.sum_prod_type]
  calc
    _ = ∑ x, ρ x • K ^ n := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_tail f K hf n x,Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => rfl
    _ = _ := by rw [← Finset.sum_smul,hρ,one_smul]

end Chain

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
