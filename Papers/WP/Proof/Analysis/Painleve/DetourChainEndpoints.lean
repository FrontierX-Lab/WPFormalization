import Papers.WP.Proof.Analysis.Painleve.DetourChainDefinition

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

theorem previousGap_nonneg {c : ℕ → ℝ} {n i : ℕ} {r : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hi : i<n) : 0≤previousGap c r i := by
  by_cases h0 : i=0
  · simp only [previousGap,ite_eq_left h0]
    positivity
  · rw [previousGap,ite_eq_right h0]
    exact sub_nonneg.mpr (hc (show i-1∈Iio n from (Nat.sub_le i 1).trans_lt hi) hi (Nat.sub_le i 1))

theorem nextGap_nonneg {c : ℕ → ℝ} {n i : ℕ} {r : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hi : i<n) : 0≤nextGap c n r i := by
  by_cases hn : i+1<n
  · rw [nextGap,ite_eq_left hn]
    exact sub_nonneg.mpr (hc hi hn (by omega))
  · simp only [nextGap,ite_eq_right hn]
    positivity

theorem finalPiece_zero (c r L : ℝ) : (finalPiece c r L).eval 0=(c+r : ℝ) := by
  by_cases h : c+r≤L
  · rw [finalPiece,ite_eq_left h,line_zero]
  · simp [finalPiece,h,Piece.eval,circleMap]

theorem finalPiece_one (c r L : ℝ) : (finalPiece c r L).eval 1=(max L (c+r) : ℝ) := by
  by_cases h : c+r≤L
  · rw [finalPiece,ite_eq_left h,line_one,max_eq_left h]
  · simp [finalPiece,h,Piece.eval,circleMap,max_eq_right (le_of_not_ge h)]

theorem circlePiece_zero (c : ℕ → ℝ) (n : ℕ) (r : ℝ) (i : ℕ) :
    (circlePiece c n r i).eval 0=leftPoint (c i) r (previousGap c r i) := by
  simp only [circlePiece,outerArc,arc_zero,leftPoint]

theorem circlePiece_one (c : ℕ → ℝ) (n : ℕ) (r : ℝ) (i : ℕ) :
    (circlePiece c n r i).eval 1=rightPoint (c i) r (nextGap c n r i) := by
  simp only [circlePiece,outerArc,arc_one,rightPoint]

theorem incoming_to_circle {c : ℕ → ℝ} {n i : ℕ} {r L : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hi : i<n) :
    (incomingPiece c n r L i).eval 1=(circlePiece c n r i).eval 0 := by
  rw [circlePiece_zero]
  by_cases h0 : i=0
  · subst i
    change (Piece.line 0 ((c 0-r : ℝ) : ℂ)).eval 1=leftPoint (c 0) r (2*r)
    rw [line_one,leftPoint_of_gap_ge hr le_rfl]
  · rw [incomingPiece,ite_eq_right h0,ite_eq_left hi,previousGap,ite_eq_right h0,
      connector_one hr (sub_nonneg.mpr (hc (show i-1∈Iio n from (Nat.sub_le i 1).trans_lt hi) hi (Nat.sub_le i 1)))]
    congr 2
    ring

theorem circle_to_incoming {c : ℕ → ℝ} {n i : ℕ} {r L : ℝ}
    (hr : 0<r) (hi : i<n) :
    (circlePiece c n r i).eval 1=(incomingPiece c n r L (i+1)).eval 0 := by
  rw [circlePiece_one,incomingPiece,ite_eq_right (by omega : i+1≠0)]
  by_cases hn : i+1<n
  · rw [ite_eq_left hn,connector_zero hr,nextGap,ite_eq_left hn]
    simp only [Nat.add_sub_cancel]
  · rw [ite_eq_right hn,finalPiece_zero,nextGap,ite_eq_right hn,rightPoint_of_gap_ge hr le_rfl]
    have he : i=n-1 := by omega
    rw [he]

theorem chainPiece_start (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) :
    (chainPiece c n r L 0).eval 0=0 := by
  by_cases hn : n=0
  · subst n
    rw [chainPiece_empty,line_zero]
  · rw [show (0 : ℕ)=2*0 by omega,chainPiece_even (by omega : 0<n),incomingPiece,ite_eq_left rfl,line_zero]

theorem chainPiece_finish (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) :
    (chainPiece c n r L (2*n)).eval 1=(chainEnd c n r L : ℝ) := by
  by_cases hn : n=0
  · subst n
    rw [chainPiece_empty,line_one]
    rfl
  · rw [chainPiece_even (by omega : 0<n),incomingPiece,ite_eq_right hn,
      ite_eq_right (lt_irrefl n),finalPiece_one,chainEnd,ite_eq_right hn]

theorem chainPiece_adjacent {c : ℕ → ℝ} {n k : ℕ} {r L : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hk : k<2*n) :
    (chainPiece c n r L k).eval 1=(chainPiece c n r L (k+1)).eval 0 := by
  have hn : 0<n := by omega
  rcases Nat.mod_two_eq_zero_or_one k with heven|hodd
  · have he : k=2*(k/2) := by omega
    have hi : k/2<n := by omega
    conv_lhs => rw [he]
    rw [chainPiece_even hn]
    have hnext : k+1=2*(k/2)+1 := by omega
    rw [hnext,chainPiece_odd hn]
    exact incoming_to_circle hr hc hi
  · have he : k=2*(k/2)+1 := by omega
    have hi : k/2<n := by omega
    conv_lhs => rw [he]
    rw [chainPiece_odd hn]
    have hnext : k+1=2*(k/2+1) := by omega
    rw [hnext,chainPiece_even hn]
    exact circle_to_incoming hr hi

end WP.Analysis.HuYanDetour
