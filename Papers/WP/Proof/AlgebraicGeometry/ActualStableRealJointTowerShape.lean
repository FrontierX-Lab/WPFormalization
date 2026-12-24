import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerOrder

/-! The four backgrounds of order less than six in every stable weight at least six. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Universal Polynomial

variable {m : ℕ}

def tip (i : Fin m) (a b : ℕ) : Fin m → ℕ :=
  let l := shape (m := m) a b 0
  Function.update l i (l i + 1)

theorem tip_weight (hm : 6 ≤ m) (i : Fin m) (a b : ℕ) :
    (∑ j, (j.val + 1) * tip i a b j) = a + 2*b + (i.val + 1) := by
  unfold tip
  rw [background_degree_update,shape_weight hm]
  simp

theorem tip_perm (hm : 6 ≤ m) (i : Fin m) (a b : ℕ) :
    ((i.val + 2) :: (List.replicate a 2 ++ List.replicate b 3)).Perm
      (backgroundDegrees (tip i a b)) := by
  have hi : 0 < tip i a b i := by simp [tip]
  have hp := background_cons_update_perm _ i hi
  unfold tip at hp
  rwa [update_raise_lower,shape_degrees hm,List.replicate_zero,List.append_nil] at hp

private theorem grade_succ (l : Fin m → ℕ) (i : Fin m) :
    grade (Function.update l i (l i + 1)) = grade l + min (i.val+1) 3 := by
  unfold grade
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => min (j.val+1) 3 * l j) (Finset.mem_univ i)]
  rw [Function.update_self,mul_add,mul_one,← add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem small (hm : 6 ≤ m) (l : Fin m → ℕ) (h : grade l ≤ 2) :
    ∃ a b, l = shape a b 0 ∧ a + 2*b ≤ 2 := by
  let a := l ⟨0,by omega⟩
  let b := l ⟨1,by omega⟩
  have he : l = shape a b 0 := by
    funext i
    rcases i with ⟨n,hi⟩
    rcases n with _|_|n
    · rfl
    · rfl
    let i : Fin m := ⟨n+2,hi⟩
    have ht : min (i.val+1) 3 * l i ≤ grade l :=
      Finset.single_le_sum (f := fun j : Fin m => min (j.val+1) 3 * l j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [min_eq_right (by simp [i])] at ht
    have hz : l i = 0 := by omega
    simpa [i,shape] using hz
  refine ⟨a,b,he,?_⟩
  rw [he] at h
  have hgrade : grade (shape (m := m) a b 0) = a + 2*b := by
    clear h he
    obtain ⟨k,rfl⟩ : ∃ k, m = k + 2 := ⟨m-2,by omega⟩
    norm_num [Fin.sum_univ_succ,grade,shape]
  rwa [hgrade] at h

theorem short (hm : 6 ≤ m) {l : Fin m → ℕ} (hl : l ∈ backgrounds m) (h : grade l ≤ 5) :
    ∃ (i : Fin m) (a b : ℕ), l = tip i a b ∧ a + 2*b ≤ 2 ∧ a + 2*b + (i.val+1) = m := by
  have hw := (mem_backgrounds_iff _ _).mp hl
  obtain ⟨i,hi,hn⟩ : ∃ i : Fin m, 3 ≤ i.val ∧ 0 < l i := by
    by_contra! hc
    have he : grade l = ∑ j, (j.val + 1) * l j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < 3
      · rw [min_eq_left (by omega)]
      simp [show l j = 0 from Nat.eq_zero_of_le_zero (hc j (by omega))]
    omega
  let k := Function.update l i (l i - 1)
  have e : Function.update k i (k i + 1) = l := update_lower_raise l i hn
  have hu := grade_succ k i
  rw [e,min_eq_right (by omega)] at hu
  obtain ⟨a,b,hk,hab⟩ := small hm k (by omega)
  refine ⟨i,a,b,?_,hab,?_⟩
  · unfold tip
    rw [← hk,e]
  rw [← e,hk,show Function.update _ _ _ = tip i a b from rfl,tip_weight hm] at hw
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
