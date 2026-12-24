import Papers.WP.Proof.Analysis.Painleve.DetourChainEndpoints

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set
open scoped BigOperators

theorem finalPiece_cost (c r L : ℝ) : (finalPiece c r L).cost=max 0 (L-c-r) := by
  by_cases h : c+r≤L
  · rw [finalPiece,ite_eq_left h]
    change ‖(L : ℂ)-((c+r : ℝ) : ℂ)‖=max 0 (L-c-r)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show L-(c+r)=L-c-r by ring,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  · simp only [finalPiece,ite_eq_right h,Piece.cost,sub_self,abs_zero,mul_zero,
      max_eq_left (show L-c-r≤0 by linarith)]

theorem gap_arc_charge {r d : ℝ} (hr : 0≤r) (hd : r≤d) :
    max 0 (d-2*r)+Real.pi*r≤Real.pi*d := by
  have hm : max 0 (d-2*r)≤d-r := max_le (by linarith) (by linarith)
  have hp := mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1 : ℝ)≤2) Real.two_le_pi)) (sub_nonneg.mpr hd)
  nlinarith

theorem incoming_arc_pair_cost {c : ℕ → ℝ} {n i : ℕ} {r L : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hfirst : r≤c 0)
    (hgap : ∀ j, j+1<n → r≤c (j+1)-c j) (hi : i<n) :
    (incomingPiece c n r L i).cost+(circlePiece c n r i).cost≤
      Real.pi*(c i-(if i=0 then 0 else c (i-1))) := by
  have harc := outerArc_cost_le (c := c i) hr (previousGap_nonneg hr hc hi) (nextGap_nonneg hr hc hi)
  change (circlePiece c n r i).cost≤Real.pi*r at harc
  by_cases h0 : i=0
  · subst i
    rw [incomingPiece,ite_eq_left rfl]
    simp only [sub_zero,ite_true]
    change ‖((c 0-r : ℝ) : ℂ)-0‖+(circlePiece c n r 0).cost ≤ Real.pi*c 0
    rw [sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hfirst)]
    have hp := mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1 : ℝ)≤2) Real.two_le_pi)) (sub_nonneg.mpr hfirst)
    nlinarith
  · rw [incomingPiece,ite_eq_right h0,ite_eq_left hi,connector_cost,ite_eq_right h0]
    have hgi : r≤c i-c (i-1) := by
      have h := hgap (i-1) (by omega)
      have he : i-1+1=i := by omega
      simpa only [he] using h
    have hcharge := gap_arc_charge hr.le hgi
    linarith

theorem sum_alternating_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ k∈Finset.range (2*n+1), f k)=
      (∑ i∈Finset.range n, (f (2*i)+f (2*i+1)))+f (2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    congr 1
    ring

theorem sum_center_increments (c : ℕ → ℝ) (n : ℕ) :
    (∑ i∈Finset.range n, (c i-(if i=0 then 0 else c (i-1))))=
      if n=0 then 0 else c (n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    rcases n with _|n
    · simp
    · simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Nat.add_sub_cancel]
      ring

theorem chain_total_cost_le {c : ℕ → ℝ} {n : ℕ} {r L : ℝ}
    (hr : 0<r) (hL : 0≤L) (hc : MonotoneOn c (Iio n))
    (hfirst : 0<n → r≤c 0) (hupper : ∀ i<n, c i≤L)
    (hgap : ∀ j, j+1<n → r≤c (j+1)-c j) :
    (∑ k∈Finset.range (2*n+1), (chainPiece c n r L k).cost)≤Real.pi*L := by
  by_cases hn : n=0
  · subst n
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    simpa [chainPiece,Piece.cost,abs_of_nonneg hL] using mul_le_mul_of_nonneg_right hpi hL
  · have hnp : 0<n := by omega
    rw [sum_alternating_pairs]
    have hsum : (∑ i∈Finset.range n,
        ((chainPiece c n r L (2*i)).cost+(chainPiece c n r L (2*i+1)).cost))≤Real.pi*c (n-1) := by
      calc
        _ ≤ ∑ i∈Finset.range n, Real.pi*(c i-(if i=0 then 0 else c (i-1))) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [chainPiece_even hnp,chainPiece_odd hnp]
          exact incoming_arc_pair_cost hr hc (hfirst hnp) hgap (Finset.mem_range.mp hi)
        _ = _ := by rw [← Finset.mul_sum,sum_center_increments,ite_eq_right hn]
    have hfinal : (chainPiece c n r L (2*n)).cost≤L-c (n-1) := by
      rw [chainPiece_even hnp,incomingPiece,ite_eq_right hn,ite_eq_right (lt_irrefl n),finalPiece_cost]
      exact max_le (sub_nonneg.mpr (hupper (n-1) (by omega))) (by linarith)
    have hlast := hupper (n-1) (by omega)
    have hp := mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1 : ℝ)≤2) Real.two_le_pi)) (sub_nonneg.mpr hlast)
    linarith

end WP.Analysis.HuYanDetour
