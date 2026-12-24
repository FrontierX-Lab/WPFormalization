import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialConvolution

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open Finset WP.V5.Task2.CriticalMoving

/-- The source's q<=K/w forces at least one coordinate to reach q. The
outside-maximum condition puts that SAME coordinate below K-q. -/
theorem outsideMaximum_coordinate_exists (w K q : ℕ) (hw : 1 ≤ w) (hq : 1 ≤ q)
    (hqw : q ≤ K/w) (z : Fin w → Fin (K+1))
    (hz : (∑ i, (z i).val) = K)
    (ht : q ≤ K-(univ.sup fun i => (z i).val)) :
    ∃ j : Fin w, q ≤ (z j).val ∧ (z j).val ≤ K-q := by
  have hwq : q*w ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < w)).1 hqw
  have hmax : univ.sup (fun i => (z i).val) ≤ K-q := by omega
  by_contra hn
  have he (i : Fin w) : (z i).val ≤ q-1 := by
    have hi : (z i).val ≤ univ.sup (fun i => (z i).val) :=
      Finset.le_sup (s := (univ : Finset (Fin w))) (f := fun i => (z i).val) (mem_univ i)
    have hnq : ¬q ≤ (z i).val := by
      intro h
      exact hn ⟨i,h,hi.trans hmax⟩
    omega
  have hs : K ≤ w*(q-1) := by
    calc
      _ = ∑ i : Fin w, (z i).val := hz.symm
      _ ≤ ∑ _i : Fin w, (q-1) := sum_le_sum fun i _ => he i
      _ = _ := by simp
  have hq1 : q-1+1=q := by omega
  nlinarith

/-- Cover the exact capped-root sector by its actual coordinate events. -/
theorem factorialOutsideMaximum_coordinate_cover (w K q : ℕ)
    (hw : 1 ≤ w) (hq : 1 ≤ q) (hqw : q ≤ K/w) :
    factorialOutsideMaximum w K q ≤
      ∑ j : Fin w, ∑ z : Fin w → Fin (K+1),
        if (∑ i, (z i).val) = K ∧ q ≤ (z j).val ∧ (z j).val ≤ K-q then
          ∏ i, ((z i).val.factorial : ℝ) else 0 := by
  classical
  rw [factorialOutsideMaximum,sum_comm]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · obtain ⟨j,hj₁,hj₂⟩ := outsideMaximum_coordinate_exists w K q hw hq hqw z hz.1 hz.2
    have hsingle := single_le_sum
      (s := (univ : Finset (Fin w)))
      (f := fun j : Fin w => if (∑ i, (z i).val) = K ∧ q ≤ (z j).val ∧ (z j).val ≤ K-q then
        ∏ i, ((z i).val.factorial : ℝ) else 0)
      (fun i _ => by split_ifs <;> positivity) (mem_univ j)
    rw [ite_eq_left (show (∑ i, (z i).val) = K ∧ q ≤ (z j).val ∧ (z j).val ≤ K-q
      from ⟨hz.1,hj₁,hj₂⟩)] at hsingle
    exact hsingle
  · exact sum_nonneg fun j _ => by split_ifs <;> positivity

/-- Exact coordinate deletion followed by the already proved full convolution.
The two-factor endpoint sum is retained literally for the final scalar step. -/
theorem factorialBox_coordinate_interval_bound (w K q : ℕ) (j : Fin (w+2)) :
    (∑ z : Fin (w+2) → Fin (K+1),
      if (∑ i, (z i).val) = K ∧ q ≤ (z j).val ∧ (z j).val ≤ K-q then
        ∏ i, ((z i).val.factorial : ℝ) else 0) ≤
    (3 : ℝ)^w*(∑ a ∈ Icc q (K-q), (a.factorial : ℝ)*((K-a).factorial : ℝ)) := by
  classical
  rw [factorialBox_coordinate (w+1) K K j (fun a => q ≤ a ∧ a ≤ K-q)]
  calc
    _ ≤ ∑ a : Fin (K+1), if q ≤ a.val ∧ a.val ≤ K-q then
        (a.val.factorial : ℝ)*((3 : ℝ)^w*((K-a.val).factorial : ℝ)) else 0 := by
      apply sum_le_sum
      intro a _
      by_cases hq : q ≤ a.val ∧ a.val ≤ K-q
      · rw [ite_eq_left ⟨hq,by omega⟩,ite_eq_left hq]
        exact mul_le_mul_of_nonneg_left (by simpa using factorialBox_bound (w+1) K (K-a.val) (by omega)) (by positivity)
      · rw [ite_eq_right (by tauto),ite_eq_right hq]
    _ = (3 : ℝ)^w*(∑ a ∈ Icc q (K-q), (a.factorial : ℝ)*((K-a).factorial : ℝ)) := by
      have he : ((range (K+1)).filter fun a => q ≤ a ∧ a ≤ K-q) = Icc q (K-q) := by
        ext a
        simp only [mem_filter,mem_range,mem_Icc]
        omega
      calc
        _ = (3 : ℝ)^w*(∑ a : Fin (K+1),
            if q ≤ a.val ∧ a.val ≤ K-q then (a.val.factorial : ℝ)*((K-a.val).factorial : ℝ) else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          split_ifs <;> ring
        _ = _ := by
          rw [Fin.sum_univ_eq_sum_range (fun a : ℕ =>
            if q ≤ a ∧ a ≤ K-q then (a.factorial : ℝ)*((K-a).factorial : ℝ) else 0) (K+1),←sum_filter,he]

theorem factorialOutsideMaximum_one (K q : ℕ) (hq : 1 ≤ q) :
    factorialOutsideMaximum 1 K q = 0 := by
  classical
  unfold factorialOutsideMaximum
  apply sum_eq_zero
  intro z _
  have hn : ¬((∑ i : Fin 1, (z i).val) = K ∧
      q ≤ K-(univ.sup fun i => (z i).val)) := by
    rintro ⟨hs,ht⟩
    have hz : (z 0).val=K := by simpa using hs
    have hi : (z 0).val ≤ univ.sup (fun i => (z i).val) :=
      Finset.le_sup (s := (univ : Finset (Fin 1))) (f := fun i => (z i).val) (mem_univ 0)
    omega
  exact ite_eq_right hn

/-- Complete finite-root assembly, with no endpoint estimate as a premise. -/
theorem factorialOutsideMaximum_twofactor_bound (w K q : ℕ)
    (hw : 2 ≤ w) (hq : 1 ≤ q) (hqw : q ≤ K/w) :
    factorialOutsideMaximum w K q ≤
      (3 : ℝ)^(w-2)*w*
        (∑ a ∈ Icc q (K-q), (a.factorial : ℝ)*((K-a).factorial : ℝ)) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hw
  have he : 2+v=v+2 := by omega
  rw [he] at *
  have hqw' : q ≤ K/(v+2) := by simpa only [Nat.add_comm] using hqw
  calc
    _ ≤ ∑ j : Fin (v+2), ∑ z : Fin (v+2) → Fin (K+1),
        if (∑ i, (z i).val) = K ∧ q ≤ (z j).val ∧ (z j).val ≤ K-q then
          ∏ i, ((z i).val.factorial : ℝ) else 0 :=
      factorialOutsideMaximum_coordinate_cover (v+2) K q (by omega) hq hqw'
    _ ≤ ∑ _j : Fin (v+2), (3 : ℝ)^v*
        (∑ a ∈ Icc q (K-q), (a.factorial : ℝ)*((K-a).factorial : ℝ)) :=
      sum_le_sum fun j _ => factorialBox_coordinate_interval_bound v K q j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]; ring

end WP.V5.Stage1.CriticalMovingNumerics
