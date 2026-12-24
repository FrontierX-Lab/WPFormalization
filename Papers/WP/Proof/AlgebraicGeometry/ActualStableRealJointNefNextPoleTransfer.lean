import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPoleRows

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem pole_bounds_transfer {b z : ℝ} {n : ℕ} {U V : ℕ → ℝ}
    (hu : PoleBounds b n U) (hz : 0 < z) (hz₁ : z ≤ 1)
    (h₀ : V 0 = U 0) (hr : ∀ i ≤ n + 1, V (i + 1) = U (i + 1) + z * V i) :
    PoleBounds b n V := by
  obtain ⟨hp, ho, hl⟩ := pole_ratios hu hz h₀ hr
  let x := fun i => 1 - U i / V i
  let A := ratioWeight b
  let B := weightRise b
  let S := rowScore b V
  let K := rowScore b U
  have ha (i) (hi : 0 < B i) : 0 < A i := by
    unfold B weightRise at hi
    exact mul_pos (by positivity) (by linarith)
  have hs (i) (hi : i ≤ n + 1) : S i = z * A i + (1 - x i) * K i := by
    have h₁ := hp i (by omega)
    have h₂ := hu.pos i (by omega)
    unfold S A K rowScore x
    rw [hr i hi, sub_sub_cancel]
    field_simp
    ring
  have hy (i) (hi : i ≤ n + 1) : x (i + 1) * S i = z * A i := by
    have h₁ := hp i (by omega)
    have h₂ := hp (i + 1) (by omega)
    unfold S A rowScore x
    field_simp
    linear_combination ratioWeight b i * hr i hi
  have hx₁ (i) (hi : i ≤ n + 2) : x i < 1 :=
    sub_lt_self _ (div_pos (hu.pos i hi) (hp i hi))
  have hx₀ (i) (hi : i ≤ n + 1) : 0 ≤ x (i + 1) := by
    apply sub_nonneg.mpr ((div_le_one (hp _ (by omega))).mpr _)
    rw [hr i hi]
    exact le_add_of_nonneg_right (mul_pos hz (hp _ (by omega))).le
  have hstep (i) (hi : i ≤ n) (hb : 0 < B i)
      (hg : z * (B i + 4) ≤ (1 - x i) * (S i - K i)) :
      S (i + 1) ≤ S i ∧ z * B i ≤ (1 - x (i + 1)) * (S (i + 1) - K (i + 1)) := by
    have hS : 0 < S i := div_pos (mul_pos (ha _ hb) (hp _ (by omega))) (hp _ (by omega))
    have hy' := pole_gap hz hz₁ (ha _ hb) hb hS (hu.floor _ hi hb)
      (hs _ (by omega)) (hy _ (by omega)) hg (hx₁ _ (by omega))
    have hd := hs (i + 1) (by omega)
    rw [show A (i + 1) = A i + B i from weightRise_eq _ _] at hd
    exact pole_step (hx₀ _ (by omega)) (hx₁ _ (by omega)) (hu.scaled _ hi hb)
      (hy _ (by omega)) hd hy'
  have hgap (i) (hi : i ≤ n) (hb : 0 < B i) :
      z * (B i + 4) ≤ (1 - x i) * (S i - K i) := by
    induction i with
    | zero =>
      have he : x 0 = 0 := by simp [x, h₀, (hu.pos 0 (by omega)).ne']
      have hf : B 0 + 4 = A 0 := by simp [B, A, weightRise, ratioWeight]
      rw [hf, hs _ (by omega), he]
      simp
    | succ i ih =>
      have he : B (i + 1) + 4 = B i := by simp [B, weightRise]; ring
      have hb' : 0 < B i := by linarith
      rw [he]
      exact (hstep i (by omega) hb' (ih (by omega) hb')).2
  refine ⟨hp, hl, fun i hi hb => (hstep i hi hb (hgap i hi hb)).1, ?_⟩
  intro i hi hb
  apply (hu.floor i hi hb).trans
  apply (div_le_div_iff₀ (hu.pos _ (by omega)) (hp _ (by omega))).mpr
  have h := ha i hb
  unfold A at h
  linear_combination ratioWeight b i * ho i (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
