import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDescent

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- A single lower bound per minor, with ordinary log-concavity in the second half. -/
def DirectionalBounds (d : ℕ) (D : ℕ → ℝ) : Prop :=
  let b := 2 * (d : ℝ) + 1
  ∀ j : ℕ, j + 1 < d →
    let B := b - 4 * ((j : ℝ) + 1)
    if 0 < B then
      B * D j ^ 2 * D (j + 1) ≤ max (D (j + 1) - D j) 0 *
        (ratioWeight b j * D (j + 1) ^ 2 - ratioWeight b (j + 1) * D j * D (j + 2))
    else D j * D (j + 2) ≤ D (j + 1) ^ 2

theorem directional_prefix {d : ℕ} {D U : ℕ → ℝ}
    (hd : DirectionalBounds d D) (hp : ∀ m ≤ d, 0 < D m) (h₀ : U 0 = D 0)
    (hs : ∀ m < d, U (m + 1) = U m + D (m + 1)) (j : ℕ) (hj : j + 1 < d) :
    ratioWeight (2 * (d : ℝ) + 1) (j + 1) * U j * U (j + 2) <
      ratioWeight (2 * (d : ℝ) + 1) j * U (j + 1) ^ 2 := by
  let b := 2 * (d : ℝ) + 1
  let A := ratioWeight b
  let B := fun m : ℕ => b - 4 * ((m : ℝ) + 1)
  let x := fun m => 1 - D m / U m
  let e := fun m => D m / D (m + 1)
  let K := fun m => A m * D (m + 1) / D m
  have hu (m) (hm : m ≤ d) : 0 < U m ∧ D m ≤ U m := by
    induction m with
    | zero => rw [h₀]; exact ⟨hp 0 hm, le_rfl⟩
    | succ m ih =>
      have hpos := (ih (by omega)).1
      rw [hs m (by omega)]
      exact ⟨add_pos hpos (hp _ hm), le_add_of_nonneg_left hpos.le⟩
  have hx (m) (hm : m ≤ d) : 0 ≤ x m ∧ x m < 1 ∧ (1 - x m) * U m = D m := by
    obtain ⟨hp', hl⟩ := hu m hm
    dsimp only [x]
    refine ⟨sub_nonneg.mpr ((div_le_one hp').mpr hl),
      sub_lt_self _ (div_pos (hp _ hm) hp'), ?_⟩
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp'.ne']
  have ha (m) (hm : m < d) : 0 < A m := by
    have hmd : (m : ℝ) < d := by exact_mod_cast hm
    exact mul_pos (by positivity) (by unfold b; linarith)
  have hscore (m) (hm : m < d) :
      A m + (1 - x m) * K m = A m * U (m + 1) / U m := by
    have hu' := (hu m hm.le).1
    have hp' := hp m hm.le
    rw [hs m hm]
    unfold x K
    field_simp
    ring
  have aux (i) (hi : i < d) :
      x i ≤ e i ∧ K i * x i ≤ A i - B i - 4 ∧
      ∀ m, i = m + 1 → A (m + 1) * U m * U (m + 2) < A m * U (m + 1) ^ 2 := by
    induction i with
    | zero =>
      have hD := hp 0 (by omega)
      have hD' := hp 1 (by omega)
      have he : 0 < e 0 := div_pos hD hD'
      rw [show x 0 = 0 by simp [x, h₀, hD.ne']]
      exact ⟨he.le, by simp [A, B, ratioWeight], by omega⟩
    | succ m ih =>
      have hm : m < d := by omega
      obtain ⟨he, hscale, _⟩ := ih hm
      have hA : A (m + 1) - A m = B m := by simp [A, B, ratioWeight]; ring
      obtain ⟨hmono, hK, hdrop⟩ := descent_ratios (hp m hm.le) (hp (m + 1) hi.le)
        (hp (m + 2) hi) (ha m hm) hA (hd m hi)
      obtain ⟨hy₀, hy₁, hy⟩ := hx (m + 1) hi.le
      have hf : e m * D (m + 1) = D m := div_mul_cancel₀ _ (hp _ hi.le).ne'
      have hr := ratio_identity (hu m hm.le).1 (hs m hm) (hx m hm.le).2.2 hy hf
      have hye : x (m + 1) ≤ e m := by
        have h := mul_le_mul_of_nonneg_left (show 1 ≤ 1 - x m + e m by linarith) hy₀
        rw [hr, mul_one] at h
        exact h
      have hS : x (m + 1) * (A m + (1 - x m) * K m) = A m := by
        rw [hscore m hm]
        apply mul_right_cancel₀ (hu m hm.le).1.ne'
        rw [mul_assoc, div_mul_cancel₀ _ (hu m hm.le).1.ne']
        linear_combination A m * (hs m hm) - A m * hy
      have ht := descent_step hA hy₀ hy₁ hye hK hscale hS hdrop
      refine ⟨hye.trans hmono, ?_, ?_⟩
      · rw [show A (m + 1) - B (m + 1) - 4 = A m by simp [A, B, ratioWeight]; ring]
        have hk : 0 < K m := div_pos (mul_pos (ha m hm) (hp _ hi.le)) (hp _ hm.le)
        apply (mul_le_mul hK hye hy₀ hk.le).trans
        unfold e
        have hD := hp m hm.le
        have hD' := hp (m + 1) hi.le
        field_simp
        exact le_rfl
      intro n hn
      cases Nat.succ.inj hn
      change A (m + 1) + (1 - x (m + 1)) * K (m + 1) < _ at ht
      rw [hscore (m + 1) hi, hscore m hm] at ht
      have hh := (div_lt_div_iff₀ (hu _ hi.le).1 (hu _ hm.le).1).mp ht
      convert hh using 1 <;> ring
  exact (aux (j + 1) hj).2.2 j rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
