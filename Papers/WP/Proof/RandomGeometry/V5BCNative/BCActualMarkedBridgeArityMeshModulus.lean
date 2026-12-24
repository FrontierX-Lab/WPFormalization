import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshTail

/-! A deterministic modulus of continuity from the original traversal mesh bounds. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private def arityMeshLowerIndex (k : ℕ) (t : Icc (0 : ℝ) 1) : ℕ :=
  ⌊(t : ℝ) * (32 : ℝ)^k⌋₊

private theorem arityMeshLowerIndex_le (k : ℕ) (t : Icc (0 : ℝ) 1) :
    arityMeshLowerIndex k t ≤ 32^k := by
  have hFloor := Nat.floor_le (show 0 ≤ (t : ℝ) * (32 : ℝ)^k by positivity [t.2.1])
  have hBound : (t : ℝ) * (32 : ℝ)^k ≤ (32 : ℝ)^k :=
    mul_le_of_le_one_left (by positivity) t.2.2
  unfold arityMeshLowerIndex
  exact_mod_cast hFloor.trans hBound

private theorem arityMeshLowerIndex_next (k : ℕ) (t : Icc (0 : ℝ) 1) :
    32 * arityMeshLowerIndex k t ≤ arityMeshLowerIndex (k + 1) t ∧
      arityMeshLowerIndex (k + 1) t < 32 * (arityMeshLowerIndex k t + 1) := by
  have hN : 0 ≤ (t : ℝ) * (32 : ℝ)^k := by positivity [t.2.1]
  have hN' : 0 ≤ (t : ℝ) * (32 : ℝ)^(k + 1) := by positivity [t.2.1]
  have hlo := mul_le_mul_of_nonneg_left (Nat.floor_le hN) (show (0 : ℝ) ≤ 32 by norm_num)
  have hhi := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((t : ℝ) * (32 : ℝ)^k))
    (show (0 : ℝ) < 32 by norm_num)
  unfold arityMeshLowerIndex
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  · apply (Nat.floor_lt hN').2
    push_cast
    rw [pow_succ]
    linarith

private theorem arityMesh_refine (k i : ℕ) (hi : i ≤ 32 ^ k) :
    actualMarkedArityMesh (k + 1) (32 * i) = actualMarkedArityMesh k i := by
  have hi' : 32 * i ≤ 32^(k + 1) := by
    rw [pow_succ, mul_comm (32 ^ k)]
    exact Nat.mul_le_mul_left 32 hi
  apply Subtype.ext
  rw [actualMarkedArityMesh_coe hi', actualMarkedArityMesh_coe hi, Nat.cast_mul,
    Nat.cast_ofNat, pow_succ]
  have hk : (32 : ℝ)^k ≠ 0 := by positivity
  field_simp [hk]

private theorem arityMeshLower_tendsto (t : Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => actualMarkedArityMesh k (arityMeshLowerIndex k t)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.2
  have hN (k : ℕ) : 0 < (32 : ℝ)^k := by positivity
  have hB (k : ℕ) :
      0 ≤ (t : ℝ) - (actualMarkedArityMesh k (arityMeshLowerIndex k t) : ℝ) ∧
        (t : ℝ) - (actualMarkedArityMesh k (arityMeshLowerIndex k t) : ℝ) ≤
          (1 / 32 : ℝ)^k := by
    rw [actualMarkedArityMesh_coe (arityMeshLowerIndex_le k t)]
    unfold arityMeshLowerIndex
    have hlo := Nat.floor_le (show 0 ≤ (t : ℝ) * (32 : ℝ)^k by positivity [t.2.1])
    have hhi := Nat.lt_floor_add_one ((t : ℝ) * (32 : ℝ)^k)
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ (hN k)).2 hlo), ?_⟩
    rw [div_pow, one_pow, sub_div' (hN k).ne']
    exact (div_le_div_iff_of_pos_right (hN k)).2 (by linarith)
  have h := squeeze_zero (fun k => (hB k).1) (fun k => (hB k).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hConst : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hConst.sub h

private theorem arityMesh_segment_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {L : ℝ}
    (h : f ∈ actualMarkedArityMeshBounded L) (k i d : ℕ) (hi : i + d ≤ 32 ^ k) :
    |f (actualMarkedArityMesh k (i + d)) - f (actualMarkedArityMesh k i)| ≤
      (d : ℝ) * (L * (1 / 2 : ℝ)^k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi' : i + d < 32^k := by omega
    have hStep := h k (i + d) hi'
    have hDiff := abs_add_le
      (f (actualMarkedArityMesh k ((i + d) + 1)) - f (actualMarkedArityMesh k (i + d)))
      (f (actualMarkedArityMesh k (i + d)) - f (actualMarkedArityMesh k i))
    rw [sub_add_sub_cancel] at hDiff
    refine hDiff.trans ((add_le_add hStep (ih hi'.le)).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

private theorem arityMeshLower_step_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {L : ℝ}
    (h : f ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L) (k : ℕ) (t : Icc (0 : ℝ) 1) :
    |f (actualMarkedArityMesh (k + 1) (arityMeshLowerIndex (k + 1) t)) -
        f (actualMarkedArityMesh k (arityMeshLowerIndex k t))| ≤
      32 * L * (1 / 2 : ℝ)^(k + 1) := by
  obtain ⟨hlo, hhi⟩ := arityMeshLowerIndex_next k t
  let i := 32 * arityMeshLowerIndex k t
  let d := arityMeshLowerIndex (k + 1) t - i
  have heq : i + d = arityMeshLowerIndex (k + 1) t := by dsimp [i, d]; omega
  have hd : d ≤ 32 := by
    have hf : 32 * (arityMeshLowerIndex k t + 1) = i + 32 := by
      dsimp [i]; rw [Nat.mul_add, mul_one]
    rw [hf] at hhi
    omega
  have hLocal := arityMesh_segment_bound h (k + 1) i d
    (heq.symm ▸ arityMeshLowerIndex_le (k + 1) t)
  rw [heq] at hLocal
  have hFib : actualMarkedArityMesh (k + 1) i = actualMarkedArityMesh k (arityMeshLowerIndex k t) :=
    arityMesh_refine k _ (arityMeshLowerIndex_le k t)
  rw [hFib] at hLocal
  have hd' : (d : ℝ) ≤ 32 := by exact_mod_cast hd
  exact hLocal.trans ((mul_le_mul_of_nonneg_right hd' (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

private theorem arityMeshLower_chain {f : C(Icc (0 : ℝ) 1, ℝ)} {L : ℝ}
    (h : f ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L) (t : Icc (0 : ℝ) 1)
    (k d : ℕ) :
    |f (actualMarkedArityMesh (k + d) (arityMeshLowerIndex (k + d) t)) -
        f (actualMarkedArityMesh k (arityMeshLowerIndex k t))| ≤
      32 * L * ((1 / 2 : ℝ)^k - (1 / 2 : ℝ)^(k + d)) := by
  let g (j : ℕ) := f (actualMarkedArityMesh j (arityMeshLowerIndex j t))
  change |g (k + d) - g k| ≤ _
  induction d with
  | zero => simp
  | succ d ih =>
    have hStep : |g (k + d + 1) - g (k + d)| ≤ 32 * L * (1 / 2 : ℝ)^(k + d + 1) :=
      arityMeshLower_step_bound h hL (k + d) t
    have hDiff := abs_add_le (g (k + d + 1) - g (k + d)) (g (k + d) - g k)
    rw [sub_add_sub_cancel] at hDiff
    refine hDiff.trans ((add_le_add hStep ih).trans_eq ?_)
    change 32 * L * (1 / 2 : ℝ)^(k + d + 1) +
      32 * L * ((1 / 2 : ℝ)^k - (1 / 2 : ℝ)^(k + d)) =
      32 * L * ((1 / 2 : ℝ)^k - (1 / 2 : ℝ)^(k + d + 1))
    rw [pow_succ (1 / 2 : ℝ) (k + d)]
    ring

/-- Mesh control bounds the distance between any path value and the
value at its last mesh point. -/
theorem actualMarkedArityMesh_approximation_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {L : ℝ}
    (h : f ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L) (k : ℕ) (t : Icc (0 : ℝ) 1) :
    |f t - f (actualMarkedArityMesh k (arityMeshLowerIndex k t))| ≤ 32 * L * (1 / 2 : ℝ)^k := by
  let g (j : ℕ) := f (actualMarkedArityMesh j (arityMeshLowerIndex j t))
  have hCont : Tendsto g atTop (𝓝 (f t)) := f.continuous.continuousAt.tendsto.comp
    (arityMeshLower_tendsto t)
  have hLim := (hCont.sub (tendsto_const_nhds (x := g k))).abs
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop k] with j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (arityMeshLower_chain h hL t k d).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

private theorem arityMeshLower_neighbours (k : ℕ) (s t : Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hGap : (t : ℝ) - (s : ℝ) ≤ (1 / 32 : ℝ) ^ k) :
    arityMeshLowerIndex k s ≤ arityMeshLowerIndex k t ∧
      arityMeshLowerIndex k t ≤ arityMeshLowerIndex k s + 1 := by
  have hN : 0 < (32 : ℝ)^k := by positivity
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hst' hN.le), ?_⟩
  rw [div_pow, one_pow] at hGap
  have hDiff := (le_div_iff₀ hN).1 hGap
  have hFloor := Nat.lt_floor_add_one ((s : ℝ) * (32 : ℝ)^k)
  have hT : 0 ≤ (t : ℝ) * (32 : ℝ)^k := by positivity [t.2.1]
  change ⌊(t : ℝ) * (32 : ℝ)^k⌋₊ ≤ arityMeshLowerIndex k s + 1
  apply Nat.lt_succ_iff.mp
  apply (Nat.floor_lt hT).2
  push_cast
  dsimp [arityMeshLowerIndex]
  nlinarith

/-- A mesh-controlled path has a uniform, explicit modulus of continuity
on the original traversal interval. -/
theorem actualMarkedArityMesh_modulus {f : C(Icc (0 : ℝ) 1, ℝ)} {L : ℝ}
    (h : f ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L) (k : ℕ)
    (s t : Icc (0 : ℝ) 1) (hGap : |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ) ^ k) :
    |f t - f s| ≤ 65 * L * (1 / 2 : ℝ)^k := by
  wlog hst : s ≤ t generalizing s t
  · exact (abs_sub_comm (f t) (f s)).trans_le (this t s
      ((abs_sub_comm (s : ℝ) (t : ℝ)).trans_le hGap) (le_of_lt (lt_of_not_ge hst)))
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  rw [abs_of_nonneg (sub_nonneg.mpr hst')] at hGap
  obtain ⟨hI, hJ⟩ := arityMeshLower_neighbours k s t hst hGap
  let i := arityMeshLowerIndex k s
  let j := arityMeshLowerIndex k t
  let d := j - i
  let gs := actualMarkedArityMesh k i
  let gt := actualMarkedArityMesh k j
  have hEq : i + d = j := Nat.add_sub_of_le hI
  have hdN : d ≤ 1 := by
    change j ≤ i + 1 at hJ
    omega
  have hd : (d : ℝ) ≤ 1 := by exact_mod_cast hdN
  have hGt := actualMarkedArityMesh_approximation_bound h hL k t
  have hGs := actualMarkedArityMesh_approximation_bound h hL k s
  have hMid := arityMesh_segment_bound h k i d (hEq.symm ▸ arityMeshLowerIndex_le k t)
  rw [hEq] at hMid
  have hMid' : |f gt - f gs| ≤ L * (1 / 2 : ℝ)^k := by
    exact hMid.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ L * (1 / 2 : ℝ)^k))
  have hDiff : |f t - f s| ≤ |f t - f gt| + |f gt - f gs| + |f gs - f s| := by
    have h₁ := abs_add_le (f t - f gt + (f gt - f gs)) (f gs - f s)
    have h₂ := abs_add_le (f t - f gt) (f gt - f gs)
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at h₁
    rw [sub_add_sub_cancel] at h₂
    exact h₁.trans (add_le_add h₂ le_rfl)
  change |f t - f gt| ≤ _ at hGt
  change |f s - f gs| ≤ _ at hGs
  rw [abs_sub_comm] at hGs
  exact hDiff.trans ((add_le_add (add_le_add hGt hMid') hGs).trans_eq (by ring))


end WP.V5.Brownian.BC.OrdinaryOffspring
