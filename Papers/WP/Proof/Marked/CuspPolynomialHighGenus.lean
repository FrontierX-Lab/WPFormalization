import Papers.WP.Proof.Marked.CuspPolynomialSums

/-! The original high-marking KdV genus update preserves the order bound in
the cusp count. Each binomial contribution pays for its own cutoff loss. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

private theorem sum_cusp_choose_bounded (n L : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ q > L, f q = 0) :
    (∑ q ∈ range (n+1),(n.choose q:ℝ)*f q) =
      ∑ q ∈ range (L+1),(n.choose q:ℝ)*f q := by
  trans ∑ q ∈ range (n+L+1),(n.choose q:ℝ)*f q
  · apply sum_subset (range_mono (by omega))
    intro q _ hq
    have hz := Nat.choose_eq_zero_of_lt (n := n) (k := q) (by
      simp only [mem_range] at hq
      omega)
    simp only [hz,Nat.cast_zero,zero_mul]
  · symm
    apply sum_subset (range_mono (by omega))
    intro q _ hq
    have hz : L < q := by simp only [mem_range] at hq; omega
    rw [hzero q hz,mul_zero]

set_option maxHeartbeats 800000 in
theorem formalGenus_high_cusp_polynomial_step (P : PsiTheory) (Y : ℝ) (K : ℕ)
    (hProfile : SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y (1::List.replicate n 0)) (K+1))
    (hCusp : SeriesCuspPolynomialThrough (formalCusp P Y) K)
    (hGenus : SeriesCuspPolynomialThrough (formalGenus P Y) K) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K+1 ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = PowerSeries.coeff (K+1) (formalGenus P Y (n+2)) := by
  let L := K+1
  let V := formalHierarchyJet P Y
  let f (j s n : ℕ) : ℝ :=
    if Stable j (s+2) ∧ 1 ≤ 2*j+s ∧ 2*j+s ≤ L then
      smallW P Y j (List.replicate (s+2) 0) *
        PowerSeries.coeff L (ratioSeries Y V (n+2) j s)
    else 0
  have hZero (j s : ℕ) (hs : L < s) (n : ℕ) : f j s n = 0 := by
    have h : ¬(Stable j (s+2) ∧ 1 ≤ 2*j+s ∧ 2*j+s ≤ L) := by omega
    simp only [f,ite_eq_right h]
  have hOne (j : ℕ) :
      ∃ q : Polynomial ℝ, q.natDegree ≤ L ∧ ∀ n : ℕ,
        q.eval (n:ℝ)=∑ s ∈ range (L+1),(n.choose s:ℝ)*f j s n := by
    apply finite_cusp_loss_polynomial L (f j)
    intro s _
    let r := 2*j+s
    by_cases hb : Stable j (s+2) ∧ 1 ≤ r ∧ r ≤ L
    · let p₀ := s+2
      have hLK : L-r ≤ K := by have hb' := hb.2.1; unfold L; omega
      obtain ⟨Q,hQ,hQv⟩ := ratioSeries_cusp_polynomial_loss Y V (fun _ => 1)
        p₀ j s L (by unfold p₀; omega) hb.2.2
        (fun b _ i hi => by
          have h := series_cusp_polynomial_add_markings (formalCusp P Y) (p₀-s+b) K hCusp
          simpa only [V,formalHierarchyJet,Nat.add_comm (p₀-s+b)] using h i (hi.trans hLK))
        (fun b _ i hi => by
          have h := series_cusp_polynomial_add_markings (formalGenus P Y) (p₀+2*b) K hGenus
          simpa only [V,formalHierarchyJet,Nat.add_comm (p₀+2*b)] using h i (hi.trans hLK))
        (series_cusp_polynomial_constant 1 _)
      let Z : Polynomial ℝ := Polynomial.X-Polynomial.C (s:ℝ)
      have hZ : Z.natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      let b := smallW P Y j (List.replicate (s+2) 0)
      refine ⟨Polynomial.C b * Q.comp Z,?_,?_⟩
      · have hh := (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hZ).trans_eq
          (Nat.mul_one _))).trans hQ
        exact (Polynomial.natDegree_mul_le.trans (by
          simpa only [Polynomial.natDegree_C,zero_add] using hh)).trans
          (Nat.sub_le_sub_left (by omega) _)
      · intro n hn
        have hc : (n:ℝ)-s = ((n-s:ℕ):ℝ) := by rw [Nat.cast_sub hn]
        have hp : p₀+(n-s)=n+2 := by unfold p₀; omega
        simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Z,Polynomial.eval_sub,
          Polynomial.eval_X,hc,hQv,mul_one,hp,f,← show r=2*j+s by rfl,ite_eq_left hb,b]
    · exact ⟨0,by simp,by intro n _; simp only [f,← show r=2*j+s by rfl,ite_eq_right hb,
        Polynomial.eval_zero]⟩
  obtain ⟨T,hT,heT⟩ := polynomial_cusp_finset_sum (range (L+1)) L
    (fun j n => ∑ s ∈ range (L+1),(n.choose s:ℝ)*f j s n) (fun j _ => hOne j)
  obtain ⟨U,hU,heU⟩ := series_cusp_polynomial_add_markings
    (fun n => formalProfile P Y (1::List.replicate n 0)) 1 L hProfile L le_rfl
  refine ⟨U-Polynomial.C 3*T,(Polynomial.natDegree_sub_le _ _).trans
    (max_le hU (Polynomial.natDegree_mul_le.trans (by
      simpa only [Polynomial.natDegree_C,zero_add] using hT))),?_⟩
  intro n
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,heU,heT,
    formalGenus_kdv_coefficient P Y (n+2) (by omega)]
  have hp1 : n+2-1=n+1 := by omega
  have hp2 : n+2-2=n := by omega
  unfold genusSeries
  simp only [hp1,hp2,map_sub,map_sum,PowerSeries.coeff_C_mul]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← sum_cusp_choose_bounded n L (fun s => f j s n) (fun s hs => hZero j s hs n)]
  apply sum_congr rfl
  intro s _
  by_cases h : Stable j (s+2) ∧ 1 ≤ 2*j+s ∧ 2*j+s ≤ L
  · change Stable j (s+2) ∧ 1 ≤ 2*j+s ∧ 2*j+s ≤ K+1 at h
    simp only [f,L,ite_eq_left h,PowerSeries.coeff_C_mul,V,formalHierarchyJet]
    ring
  · change ¬(Stable j (s+2) ∧ 1 ≤ 2*j+s ∧ 2*j+s ≤ K+1) at h
    simp only [f,L,ite_eq_right h,map_zero,mul_zero]

end WP.HigherOrder
