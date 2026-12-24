import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextScore

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Weighted adjacent minors of any prefix sum with the stated local difference bounds. -/
theorem weighted_prefix_minors {b : ℝ} {d : ℕ} {D U : ℕ → ℝ} (hb : 0 < b)
    (hd : DifferenceBounds b d D) (h₀ : U 0 = D 0)
    (hs : ∀ m < d, U (m + 1) = U m + D (m + 1))
    (j : ℕ) (hj : j + 1 < d) :
    ratioWeight b (j + 1) * U j * U (j + 2) ≤ ratioWeight b j * U (j + 1) ^ 2 := by
  let x := fun m => 1 - D m / U m
  let e := fun m => if m = 0 then 0 else D (m - 1) / D m
  let B := fun m : ℕ => b - 4 * (m : ℝ)
  let C := fun m => B m / (1 - x m)
  let K := fun m => ratioWeight b m * D (m + 1) / D m
  have hu (m) (hm : m ≤ d) : 0 < U m ∧ D m ≤ U m := by
    induction m with
    | zero => rw [h₀]; exact ⟨hd.pos 0 hm, le_rfl⟩
    | succ m ih =>
      have hpos := (ih (by omega)).1
      rw [hs m (by omega)]
      exact ⟨add_pos hpos (hd.pos _ hm), le_add_of_nonneg_left hpos.le⟩
  have hx (m) (hm : m ≤ d) : 0 ≤ x m ∧ x m < 1 ∧ (1 - x m) * U m = D m := by
    obtain ⟨hp, hl⟩ := hu m hm
    dsimp only [x]
    refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr hl),
      sub_lt_self _ (div_pos (hd.pos _ hm) hp), ?_⟩
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
  have aux (i) (hi : i < d) :
      x i ≤ e i ∧ C i ≤ b ∧
      (0 < B i → b * (e i - x i) * (1 - x i) ≤ 4 * x i) ∧
      (C i + K i) * U i ≤ ratioWeight b i * U (i + 1) ∧
      ∀ m, i = m + 1 →
        ratioWeight b (m + 1) * U m * U (m + 2) ≤ ratioWeight b m * U (m + 1) ^ 2 := by
    induction i with
    | zero =>
      have hp := hd.pos 0 (by omega)
      have hx₀ : x 0 = 0 := by simp [x, h₀, hp.ne']
      have hc₀ : C 0 = b := by simp [C, B, hx₀]
      have he₀ : e 0 = 0 := by simp [e]
      rw [hc₀, hx₀, he₀]
      refine ⟨le_rfl, le_rfl, by simp, ?_, by omega⟩
      rw [hs 0 hi, h₀]
      dsimp only [K]
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      simp [ratioWeight, mul_add]
    | succ m ih =>
      have hm : m < d := by omega
      obtain ⟨he, hc, hin, hk, _⟩ := ih hm
      obtain ⟨hxx, hx₀, hx'⟩ := hx m hm.le
      obtain ⟨_, hy₀, hy'⟩ := hx (m + 1) hi.le
      have ht := hd.pos (m + 1) hi.le
      have hup := (hu m hm.le).1
      have hf : e (m + 1) * D (m + 1) = D m := by simp [e, ht.ne']
      have hh := ratio_identity hup (hs m hm) hx' hy' hf
      have hmono : e m ≤ e (m + 1) := by
        simpa only [e, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false] using hd.mono m hm
      have hinc : 0 < B m - 4 → b * (e (m + 1) - e m) ≤ 4 := by
        intro h
        have h' : 0 < b - 4 * ((m : ℝ) + 1) := by unfold B at h; linarith
        simpa only [e, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false] using hd.step m hm h'
      have hC : C m * (1 - x m) = B m :=
        div_mul_cancel₀ _ (sub_pos.mpr hx₀).ne'
      obtain ⟨hey, hcy, hiny⟩ := ratio_step hb he hmono hxx hx₀ hy₀ hh hC hc hinc hin
      have hB : B m - 4 = B (m + 1) := by simp [B]; ring
      rw [hB] at hcy hiny
      have hA : ratioWeight b (m + 1) - ratioWeight b m = B (m + 1) := by
        simp [ratioWeight, B]; ring
      have hL : K (m + 1) * D (m + 1) =
          ratioWeight b (m + 1) * (U (m + 2) - U (m + 1)) := by
        rw [hs (m + 1) hi, add_sub_cancel_left]
        exact div_mul_cancel₀ _ ht.ne'
      obtain ⟨hk', hresult⟩ := score_step hup (hu (m + 1) hi.le).1 ht (hs m hm)
        hA hy' hL hcy (hd.scale m hi) hk
      exact ⟨hey, hcy.trans hc, hiny, hk', fun n h => by cases Nat.succ.inj h; exact hresult⟩
  exact (aux (j + 1) hj).2.2.2.2 j rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
