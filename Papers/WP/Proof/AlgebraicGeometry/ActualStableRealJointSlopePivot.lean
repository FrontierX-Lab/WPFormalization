import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeRead

/-! At a fixed length only the pure tail can contribute in the first possible order. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal PowerSeries

private theorem twice (d : List ℕ) (h : ∀ i ∈ d, 2 ≤ i) :
    2 * d.length ≤ d.sum ∧ (d.sum ≤ 2 * d.length → d = List.replicate d.length 2) := by
  induction d with
  | nil => simp
  | cons i d ih =>
    obtain ⟨hb,he⟩ := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    have hi := h i List.mem_cons_self
    rw [List.sum_cons,List.length_cons]
    refine ⟨by omega,fun hs => ?_⟩
    rw [List.replicate_succ]
    exact congrArg₂ List.cons (by omega) (he (by omega))

private theorem bounded {m x k : ℕ} (hx : 3 ≤ x) (hm : x - 1 + k = m)
    (d : List ℕ) (hd : ∀ i ∈ d, 2 ≤ i) (hs : d.sum = m + d.length)
    (hl : k < d.length) (hn : ¬ (x :: List.replicate k 2).Perm d) :
    ∀ i ∈ d, 2 ≤ i ∧ i - 1 ≤ x - 2 := by
  intro i hi
  refine ⟨hd i hi,?_⟩
  by_contra! hv
  have hp := List.perm_cons_erase hi
  have hu := hp.sum_eq
  have ht := hp.length_eq
  rw [List.sum_cons] at hu
  rw [List.length_cons] at ht
  obtain ⟨hb,he⟩ := twice (d.erase i) fun j hj => hd j (List.mem_of_mem_erase hj)
  have he' : d.erase i = List.replicate k 2 :=
    (he (by omega)).trans (by rw [show (d.erase i).length = k by omega])
  apply hn
  have hz : i = x := by omega
  rw [he',hz] at hp
  exact hp.symm

variable (P : PsiTheory) (g : ℕ)

private theorem other {m x k : ℕ} (hx : 3 ≤ x) (hm : x - 1 + k = m)
    (ih : ∀ e : List ℤ, e.length < k + 1 → geometricPsi g e = P.psi g e)
    (l : Fin m → ℕ) (hl : l ∈ backgrounds m)
    (hn : ¬ (x :: List.replicate k 2).Perm (backgroundDegrees l)) :
    PowerSeries.coeff k (diff (term P g l)) = 0 := by
  rw [diff_term]
  let d := backgroundDegrees l
  by_cases hs : d.length < k + 1
  · have hz : signed P g (backgroundDegrees l) = 0 := sub_eq_zero.mpr (ih _ (by
      rw [List.length_map]
      exact hs))
    rw [hz,zero_mul,zero_mul]
  have hd : ∀ i ∈ d, 2 ≤ i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := (mem_backgroundDegrees l i).mp hi
    omega
  have ht : d.sum = m + d.length := background_dimension l hl
  have hf := bounded hx hm d hd ht (by omega) hn
  have ho := derivative_order d (x-2) hf
  have hw := weight_sum d hd
  exact mul_eq_zero_of_right _ (X_pow_dvd_iff.mp ho k (by omega))

theorem pivot (hg : 3 ≤ g) (x k : ℕ) (hx : 3 ≤ x) (hm : x - 1 + k = 3 * g - 3)
    (ih : ∀ e : List ℤ, e.length < k + 1 → geometricPsi g e = P.psi g e) :
    signed P g (x :: List.replicate k 2) = 0 := by
  let m := 3 * g - 3
  have hm' : 6 ≤ m := by unfold m; omega
  let i : Fin m := ⟨x-2,by unfold m; omega⟩
  let v := Tower.tip i k 0
  have hp : (x :: List.replicate k 2).Perm (backgroundDegrees v) := by
    have hi : i.val + 2 = x := by simp [i]; omega
    simpa only [hi,List.replicate_zero,List.append_nil] using Tower.tip_perm hm' i k 0
  have hv : v ∈ backgrounds m := by
    rw [mem_backgrounds_iff,Tower.tip_weight hm']
    simp [i,m]
    omega
  have hc := congrArg (fun p => PowerSeries.coeff k (diff p)) (cancel_backgrounds P g hg)
  simp only [diff,map_sum,map_zero] at hc
  change ∑ l ∈ backgrounds m, PowerSeries.coeff k (diff (term P g l)) = 0 at hc
  rw [Finset.sum_eq_single_of_mem v hv] at hc
  · have hv₁ : signed P g (backgroundDegrees v) = signed P g (x :: List.replicate k 2) :=
      defect_perm P g _ _ (hp.symm.map _)
    have hv₂ : symbols (backgroundDegrees v) = symbols (x :: List.replicate k 2) :=
      (hp.symm.map _).prod_eq
    rw [diff_term,hv₁,hv₂,read x k hx] at hc
    have hp' : symmetryFactor v ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      positivity
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (amplitude_ne _))).resolve_right hp'
  intro l hl hn
  apply other P g hx hm ih l hl
  intro h
  apply hn
  funext j
  rw [← background_count_at l j,← background_count_at v j]
  exact (h.symm.trans hp).count_eq _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
