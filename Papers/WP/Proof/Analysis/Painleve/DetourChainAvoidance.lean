import Papers.WP.Proof.Analysis.Painleve.DetourChainEndpoints

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

theorem real_line_away_left {a b c r t : ℝ} (hab : a ≤ b) (hc : c+r ≤ a)
    (ht : t∈Icc (0 : ℝ) 1) : r ≤ ‖(Piece.line (a : ℂ) (b : ℂ)).eval t-(c : ℂ)‖ := by
  rw [real_line_eval,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h := (real_line_parameter_bounds hab ht).1
  linarith [le_abs_self (a+t*(b-a)-c)]

theorem real_line_away_right {a b c r t : ℝ} (hab : a ≤ b) (hc : b ≤ c-r)
    (ht : t∈Icc (0 : ℝ) 1) : r ≤ ‖(Piece.line (a : ℂ) (b : ℂ)).eval t-(c : ℂ)‖ := by
  rw [real_line_eval,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h := (real_line_parameter_bounds hab ht).2
  linarith [neg_le_abs (a+t*(b-a)-c)]

/-- Every actual outer arc avoids every bad open disk, not only its neighbors. -/
theorem circlePiece_avoids {c : ℕ → ℝ} {n i j : ℕ} {r t : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hi : i<n) (hj : j<n)
    (ht : t∈Icc (0 : ℝ) 1) : r ≤ ‖(circlePiece c n r i).eval t-(c j : ℂ)‖ := by
  have hp := previousGap_nonneg hr hc hi
  have hn := nextGap_nonneg hr hc hi
  rcases lt_trichotomy j i with hlt|heq|hgt
  · apply outerArc_away_left hr hp hn ht
    rw [previousGap,ite_eq_right (by omega : i≠0)]
    have h := hc hj (show i-1∈Iio n from (Nat.sub_le i 1).trans_lt hi) (by omega : j ≤ i-1)
    linarith
  · subst j
    exact (outerArc_norm (c := c i) (dp := previousGap c r i) (dn := nextGap c n r i) (t := t) hr).ge
  · apply outerArc_away_right hr hp hn ht
    rw [nextGap,ite_eq_left (by omega : i+1<n)]
    have h := hc (show i+1∈Iio n by change i+1<n; omega) hj (by omega : i+1 ≤ j)
    linarith

/-- A connector is either a real gap outside all circles or a constant point of
the preceding outer arc, with the same all-circle avoidance property. -/
theorem connector_avoids {c : ℕ → ℝ} {n i j : ℕ} {r t : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hi : i+1<n) (hj : j<n)
    (ht : t∈Icc (0 : ℝ) 1) :
    r ≤ ‖(connector (c i) r (c (i+1)-c i)).eval t-(c j : ℂ)‖ := by
  by_cases hgap : 2*r ≤ c (i+1)-c i
  · rw [connector,ite_eq_left hgap]
    have he : c i+(c (i+1)-c i)-r=c (i+1)-r := by ring
    rw [he]
    by_cases hji : j ≤ i
    · apply real_line_away_left (by linarith) _ ht
      have h := hc hj (show i∈Iio n by change i<n; omega) hji
      linarith
    · apply real_line_away_right (by linarith) _ ht
      have h := hc hi hj (by omega : i+1 ≤ j)
      linarith
  · rw [connector_overlap_eval (lt_of_not_ge hgap)]
    have he : rightPoint (c i) r (c (i+1)-c i)=(circlePiece c n r i).eval 1 := by
      rw [circlePiece_one,nextGap,ite_eq_left hi]
    rw [he]
    exact circlePiece_avoids hr hc (by omega) hj ⟨by norm_num,le_rfl⟩

theorem finalPiece_avoids {c : ℕ → ℝ} {n j : ℕ} {r L t : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hj : j<n)
    (ht : t∈Icc (0 : ℝ) 1) :
    r ≤ ‖(finalPiece (c (n-1)) r L).eval t-(c j : ℂ)‖ := by
  by_cases hlast : c (n-1)+r ≤ L
  · rw [finalPiece,ite_eq_left hlast]
    apply real_line_away_left hlast _ ht
    have h := hc hj (show n-1∈Iio n by change n-1<n; omega) (by omega : j ≤ n-1)
    linarith
  · rw [finalPiece,ite_eq_right hlast]
    have he : (Piece.arc (c (n-1)) r 0 0).eval t=(circlePiece c n r (n-1)).eval 1 := by
      rw [circlePiece_one,nextGap,ite_eq_right (by omega : ¬n-1+1<n),rightPoint_of_gap_ge hr le_rfl]
      simp [Piece.eval,circleMap]
    rw [he]
    exact circlePiece_avoids hr hc (by omega) hj ⟨by norm_num,le_rfl⟩

theorem incomingPiece_avoids {c : ℕ → ℝ} {n i j : ℕ} {r L t : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hfirst : r ≤ c 0)
    (hi : i ≤ n) (hj : j<n) (ht : t∈Icc (0 : ℝ) 1) :
    r ≤ ‖(incomingPiece c n r L i).eval t-(c j : ℂ)‖ := by
  by_cases h0 : i=0
  · subst i
    change r ≤ ‖(Piece.line 0 ((c 0-r : ℝ) : ℂ)).eval t-(c j : ℂ)‖
    apply real_line_away_right (by linarith) _ ht
    have h := hc (show 0∈Iio n by change 0<n; omega) hj (Nat.zero_le j)
    linarith
  · rw [incomingPiece,ite_eq_right h0]
    by_cases hin : i<n
    · rw [ite_eq_left hin]
      have hi1 : i-1+1=i := Nat.sub_add_cancel (by omega)
      have h := connector_avoids (i := i-1) hr hc (by omega) hj ht
      simpa only [hi1] using h
    · rw [ite_eq_right hin]
      exact finalPiece_avoids hr hc hj ht

theorem chainPiece_avoids {c : ℕ → ℝ} {n k j : ℕ} {r L t : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hfirst : 0<n → r ≤ c 0)
    (hk : k<2*n+1) (hj : j<n) (ht : t∈Icc (0 : ℝ) 1) :
    r ≤ ‖(chainPiece c n r L k).eval t-(c j : ℂ)‖ := by
  have hn : 0<n := by omega
  rcases Nat.mod_two_eq_zero_or_one k with heven|hodd
  · have he : k=2*(k/2) := by omega
    rw [he,chainPiece_even hn]
    exact incomingPiece_avoids hr hc (hfirst hn) (by omega) hj ht
  · have he : k=2*(k/2)+1 := by omega
    rw [he,chainPiece_odd hn]
    exact circlePiece_avoids hr hc (by omega) hj ht

end WP.Analysis.HuYanDetour
