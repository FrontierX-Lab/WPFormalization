import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManySumSample

/-! Iterate the single-coordinate limit without requiring limits of the intermediate readings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open Physical Physical.Weak Filter HighCap
open scoped _root_.Topology

variable {m d : ℕ}

private theorem many_sum_cancel {ι : Type} [Fintype ι] (a c : ℝ) (b x y : ι → ℝ) :
    a + (∑ j, b j * x j) - (∑ j, b j * (x j - c * y j)) =
      a - c * (-1) * (∑ j, b j * y j) := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b _) c, ← Finset.mul_sum]
  ring

theorem many_sum (F : (Fin m → ℕ) → (Fin m → ℝ) → ℝ → ℝ) (k : Fin m → ℕ) (d : ℕ)
    (step : ∀ (r : Fin m → ℕ) (z : Fin m → ℝ) (i : Fin m), r i = k i + 1 →
      Tendsto (fun s => F r z s + ∑ j : Fin (d + 1), HighCap.signed (k i) j *
        F (Function.update r i 0) (z + Pi.single i (node j)) s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => F (fun i => k i + 1) 0 s - (-1 : ℝ) ^ m *
      HighCap.sample d k (fun j => F 0 (fun i => node (j i)) s)) (𝓝[>] 0) (𝓝 0) := by
  induction m with
  | zero =>
    have hr : (fun i => k i + 1) = (0 : Fin 0 → ℕ) := Subsingleton.elim _ _
    have hz (j : Fin 0 → Fin (d + 1)) : (fun i => node (j i)) = 0 := Subsingleton.elim _ _
    simp only [hr,HighCap.sample,hz,Fintype.prod_empty,one_mul,Fintype.sum_unique,
      pow_zero,sub_self]
    exact tendsto_const_nhds
  | succ m ih =>
    let t := fun i : Fin m => k i.succ
    let G := fun (j : Fin (d + 1)) (r : Fin m → ℕ) (z : Fin m → ℝ) =>
      F (Fin.cons 0 r) (Fin.cons (node j) z)
    have h (j : Fin (d + 1)) :
        Tendsto (fun s => G j (fun i => t i + 1) 0 s - (-1 : ℝ) ^ m *
          sample d t (fun w => G j 0 (fun i => node (w i)) s)) (𝓝[>] 0) (𝓝 0) := by
      apply ih (G j) t
      intro r z i hi
      have hr : (Fin.cons 0 r : Fin (m + 1) → ℕ) i.succ = k i.succ + 1 := by
        rw [Fin.cons_succ]
        exact hi
      have hs := step (Fin.cons 0 r) (Fin.cons (node j) z) i.succ hr
      simp only [← Fin.cons_update, many_cons_add] at hs
      exact hs
    have h₀ := step (fun i => k i + 1) 0 0 rfl
    simp only [many_first_update, zero_add, many_cons_single] at h₀
    have h₁ := tendsto_finsetSum Finset.univ fun j _ =>
      (h j).const_mul (HighCap.signed (k 0) j)
    have ht := h₀.sub h₁
    simp only [mul_zero, Finset.sum_const_zero, sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [many_sample_succ k, pow_succ]
    simp only [G, many_cons_zero, many_cons_node]
    exact many_sum_cancel _ _ (HighCap.signed (k 0)) _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
