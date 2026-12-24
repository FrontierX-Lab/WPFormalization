import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! A deterministic modulus of continuity from the original traversal mesh bounds. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The initial time of the unit traversal. -/
def spatialMeshTimeZero : Icc (0 : ℝ) 1 := ⟨0, by simp⟩

/-- The base-32 mesh on the unit traversal interval. -/
def spatialMeshTime (k i : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨min 1 ((i : ℝ) / (32 : ℝ)^k), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

/-- The grid is the unmodified quotient between its endpoints. -/
theorem spatialMeshTime_coe {k i : ℕ} (hi : i ≤ 32 ^ k) :
    (spatialMeshTime k i : ℝ) = (i : ℝ) / (32 : ℝ)^k := by
  have hPos : 0 < (32 : ℝ)^k := by positivity
  have hLe : (i : ℝ) ≤ (32 : ℝ)^k := by exact_mod_cast hi
  change min 1 ((i : ℝ) / (32 : ℝ)^k) = _
  exact min_eq_right ((div_le_iff₀ hPos).2 (by simpa only [one_mul] using hLe))

/-- Two adjacent points have exactly the grid spacing. -/
theorem spatialMeshTime_step {k i : ℕ} (hi : i < 32 ^ k) :
    (spatialMeshTime k (i + 1) : ℝ) - (spatialMeshTime k i : ℝ) =
      ((32 : ℝ)^k)⁻¹ := by
  rw [spatialMeshTime_coe (Nat.succ_le_of_lt hi), spatialMeshTime_coe hi.le, Nat.cast_succ]
  ring

private def spatialMeshLowerIndex (k : ℕ) (t : Icc (0 : ℝ) 1) : ℕ :=
  ⌊(t : ℝ) * (32 : ℝ)^k⌋₊

private theorem spatialMeshLowerIndex_le (k : ℕ) (t : Icc (0 : ℝ) 1) :
    spatialMeshLowerIndex k t ≤ 32^k := by
  have hFloor := Nat.floor_le (show 0 ≤ (t : ℝ) * (32 : ℝ)^k by positivity [t.2.1])
  have hBound : (t : ℝ) * (32 : ℝ)^k ≤ (32 : ℝ)^k :=
    mul_le_of_le_one_left (by positivity) t.2.2
  unfold spatialMeshLowerIndex
  exact_mod_cast hFloor.trans hBound

private theorem spatialMeshLowerIndex_next (k : ℕ) (t : Icc (0 : ℝ) 1) :
    32 * spatialMeshLowerIndex k t ≤ spatialMeshLowerIndex (k + 1) t ∧
      spatialMeshLowerIndex (k + 1) t < 32 * (spatialMeshLowerIndex k t + 1) := by
  have hN : 0 ≤ (t : ℝ) * (32 : ℝ)^k := by positivity [t.2.1]
  have hN' : 0 ≤ (t : ℝ) * (32 : ℝ)^(k + 1) := by positivity [t.2.1]
  have hlo := mul_le_mul_of_nonneg_left (Nat.floor_le hN) (show (0 : ℝ) ≤ 32 by norm_num)
  have hhi := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((t : ℝ) * (32 : ℝ)^k))
    (show (0 : ℝ) < 32 by norm_num)
  unfold spatialMeshLowerIndex
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  · apply (Nat.floor_lt hN').2
    push_cast
    rw [pow_succ]
    linarith

private theorem spatialMesh_refine (k i : ℕ) (hi : i ≤ 32 ^ k) :
    spatialMeshTime (k + 1) (32 * i) = spatialMeshTime k i := by
  have hi' : 32 * i ≤ 32^(k + 1) := by
    rw [pow_succ, mul_comm (32 ^ k)]
    exact Nat.mul_le_mul_left 32 hi
  apply Subtype.ext
  rw [spatialMeshTime_coe hi', spatialMeshTime_coe hi, Nat.cast_mul,
    Nat.cast_ofNat, pow_succ]
  have hk : (32 : ℝ)^k ≠ 0 := by positivity
  field_simp [hk]

private theorem spatialMeshLower_tendsto (t : Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => spatialMeshTime k (spatialMeshLowerIndex k t)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.2
  have hN (k : ℕ) : 0 < (32 : ℝ)^k := by positivity
  have hB (k : ℕ) :
      0 ≤ (t : ℝ) - (spatialMeshTime k (spatialMeshLowerIndex k t) : ℝ) ∧
        (t : ℝ) - (spatialMeshTime k (spatialMeshLowerIndex k t) : ℝ) ≤
          (1 / 32 : ℝ)^k := by
    rw [spatialMeshTime_coe (spatialMeshLowerIndex_le k t)]
    unfold spatialMeshLowerIndex
    have hlo := Nat.floor_le (show 0 ≤ (t : ℝ) * (32 : ℝ)^k by positivity [t.2.1])
    have hhi := Nat.lt_floor_add_one ((t : ℝ) * (32 : ℝ)^k)
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ (hN k)).2 hlo), ?_⟩
    rw [div_pow, one_pow, sub_div' (hN k).ne']
    exact (div_le_div_iff_of_pos_right (hN k)).2 (by linarith)
  have h := squeeze_zero (fun k => (hB k).1) (fun k => (hB k).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hConst : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hConst.sub h

/-- Adjacent base-32 grid values have a uniform geometrically decaying bound. -/
def spatialGeometricMeshBounded (ρ L : ℝ) : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | ∀ (k i : ℕ), i < 32 ^ k →
    |f (spatialMeshTime k (i + 1)) - f (spatialMeshTime k i)| ≤ L * ρ^k}

/-- Every adjacent-grid constraint is closed under convergence of paths. -/
theorem isClosed_spatialGeometricMeshBounded (ρ L : ℝ) :
    IsClosed (spatialGeometricMeshBounded ρ L) := by
  rw [show spatialGeometricMeshBounded ρ L = ⋂ (k : ℕ) (i : ℕ) (_ : i < 32 ^ k),
    {f : C(Icc (0 : ℝ) 1, ℝ) |
      |f (spatialMeshTime k (i + 1)) - f (spatialMeshTime k i)| ≤ L * ρ^k} by
    ext f
    simp only [spatialGeometricMeshBounded, mem_ofPred_eq, mem_iInter]]
  exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const _).sub (continuous_eval_const _)).abs continuous_const

private theorem spatialMesh_segment_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {ρ L : ℝ}
    (h : f ∈ spatialGeometricMeshBounded ρ L) (k i d : ℕ) (hi : i + d ≤ 32 ^ k) :
    |f (spatialMeshTime k (i + d)) - f (spatialMeshTime k i)| ≤
      (d : ℝ) * (L * ρ^k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi' : i + d < 32^k := by omega
    have hStep := h k (i + d) hi'
    have hDiff := abs_add_le
      (f (spatialMeshTime k ((i + d) + 1)) - f (spatialMeshTime k (i + d)))
      (f (spatialMeshTime k (i + d)) - f (spatialMeshTime k i))
    rw [sub_add_sub_cancel] at hDiff
    refine hDiff.trans ((add_le_add hStep (ih hi'.le)).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

private theorem spatialMeshLower_step_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {ρ L : ℝ}
    (h : f ∈ spatialGeometricMeshBounded ρ L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (k : ℕ) (t : Icc (0 : ℝ) 1) :
    |f (spatialMeshTime (k + 1) (spatialMeshLowerIndex (k + 1) t)) -
        f (spatialMeshTime k (spatialMeshLowerIndex k t))| ≤
      32 * L * ρ^(k + 1) := by
  obtain ⟨hlo, hhi⟩ := spatialMeshLowerIndex_next k t
  let i := 32 * spatialMeshLowerIndex k t
  let d := spatialMeshLowerIndex (k + 1) t - i
  have heq : i + d = spatialMeshLowerIndex (k + 1) t := by dsimp [i, d]; omega
  have hd : d ≤ 32 := by
    have hf : 32 * (spatialMeshLowerIndex k t + 1) = i + 32 := by
      dsimp [i]; rw [Nat.mul_add, mul_one]
    rw [hf] at hhi
    omega
  have hLocal := spatialMesh_segment_bound h (k + 1) i d
    (heq.symm ▸ spatialMeshLowerIndex_le (k + 1) t)
  rw [heq] at hLocal
  have hFib : spatialMeshTime (k + 1) i = spatialMeshTime k (spatialMeshLowerIndex k t) :=
    spatialMesh_refine k _ (spatialMeshLowerIndex_le k t)
  rw [hFib] at hLocal
  have hd' : (d : ℝ) ≤ 32 := by exact_mod_cast hd
  exact hLocal.trans ((mul_le_mul_of_nonneg_right hd' (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

private theorem spatialMeshLower_chain {f : C(Icc (0 : ℝ) 1, ℝ)} {ρ L : ℝ}
    (h : f ∈ spatialGeometricMeshBounded ρ L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (t : Icc (0 : ℝ) 1) (k d : ℕ) :
    |f (spatialMeshTime (k + d) (spatialMeshLowerIndex (k + d) t)) -
        f (spatialMeshTime k (spatialMeshLowerIndex k t))| ≤
      (32 * L * ρ / (1 - ρ)) * (ρ^k - ρ^(k + d)) := by
  let g (j : ℕ) := f (spatialMeshTime j (spatialMeshLowerIndex j t))
  change |g (k + d) - g k| ≤ _
  induction d with
  | zero => simp
  | succ d ih =>
    have hStep : |g (k + d + 1) - g (k + d)| ≤ 32 * L * ρ^(k + d + 1) :=
      spatialMeshLower_step_bound h hL hρ (k + d) t
    have hDiff := abs_add_le (g (k + d + 1) - g (k + d)) (g (k + d) - g k)
    rw [sub_add_sub_cancel] at hDiff
    refine hDiff.trans ((add_le_add hStep ih).trans_eq ?_)
    change 32 * L * ρ^(k + d + 1) +
      (32 * L * ρ / (1 - ρ)) * (ρ^k - ρ^(k + d)) =
      (32 * L * ρ / (1 - ρ)) * (ρ^k - ρ^(k + d + 1))
    rw [pow_succ ρ (k + d)]
    have hDen : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ₁)
    field_simp [hDen]
    ring

/-- Mesh control bounds the distance between any path value and the
value at its last mesh point. -/
theorem spatialGeometricMesh_approximation_bound {f : C(Icc (0 : ℝ) 1, ℝ)} {ρ L : ℝ}
    (h : f ∈ spatialGeometricMeshBounded ρ L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (k : ℕ) (t : Icc (0 : ℝ) 1) :
    |f t - f (spatialMeshTime k (spatialMeshLowerIndex k t))| ≤ (32 * L * ρ / (1 - ρ)) * ρ^k := by
  let g (j : ℕ) := f (spatialMeshTime j (spatialMeshLowerIndex j t))
  have hCont : Tendsto g atTop (𝓝 (f t)) := f.continuous.continuousAt.tendsto.comp
    (spatialMeshLower_tendsto t)
  have hLim := (hCont.sub (tendsto_const_nhds (x := g k))).abs
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop k] with j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (spatialMeshLower_chain h hL hρ hρ₁ t k d).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (div_nonneg (by positivity) (sub_nonneg.mpr hρ₁.le)))

private theorem spatialMeshLower_neighbours (k : ℕ) (s t : Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hGap : (t : ℝ) - (s : ℝ) ≤ (1 / 32 : ℝ) ^ k) :
    spatialMeshLowerIndex k s ≤ spatialMeshLowerIndex k t ∧
      spatialMeshLowerIndex k t ≤ spatialMeshLowerIndex k s + 1 := by
  have hN : 0 < (32 : ℝ)^k := by positivity
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hst' hN.le), ?_⟩
  rw [div_pow, one_pow] at hGap
  have hDiff := (le_div_iff₀ hN).1 hGap
  have hFloor := Nat.lt_floor_add_one ((s : ℝ) * (32 : ℝ)^k)
  have hT : 0 ≤ (t : ℝ) * (32 : ℝ)^k := by positivity [t.2.1]
  change ⌊(t : ℝ) * (32 : ℝ)^k⌋₊ ≤ spatialMeshLowerIndex k s + 1
  apply Nat.lt_succ_iff.mp
  apply (Nat.floor_lt hT).2
  push_cast
  dsimp [spatialMeshLowerIndex]
  nlinarith

/-- A mesh-controlled path has a uniform, explicit modulus of continuity
on the original traversal interval. -/
theorem spatialGeometricMesh_modulus {f : C(Icc (0 : ℝ) 1, ℝ)} {ρ L : ℝ}
    (h : f ∈ spatialGeometricMeshBounded ρ L) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (k : ℕ)
    (s t : Icc (0 : ℝ) 1) (hGap : |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ) ^ k) :
    |f t - f s| ≤ (2 * (32 * L * ρ / (1 - ρ)) + L) * ρ^k := by
  wlog hst : s ≤ t generalizing s t
  · exact (abs_sub_comm (f t) (f s)).trans_le (this t s
      ((abs_sub_comm (s : ℝ) (t : ℝ)).trans_le hGap) (le_of_lt (lt_of_not_ge hst)))
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  rw [abs_of_nonneg (sub_nonneg.mpr hst')] at hGap
  obtain ⟨hI, hJ⟩ := spatialMeshLower_neighbours k s t hst hGap
  let i := spatialMeshLowerIndex k s
  let j := spatialMeshLowerIndex k t
  let d := j - i
  let gs := spatialMeshTime k i
  let gt := spatialMeshTime k j
  have hEq : i + d = j := Nat.add_sub_of_le hI
  have hdN : d ≤ 1 := by
    change j ≤ i + 1 at hJ
    omega
  have hd : (d : ℝ) ≤ 1 := by exact_mod_cast hdN
  have hGt := spatialGeometricMesh_approximation_bound h hL hρ hρ₁ k t
  have hGs := spatialGeometricMesh_approximation_bound h hL hρ hρ₁ k s
  have hMid := spatialMesh_segment_bound h k i d (hEq.symm ▸ spatialMeshLowerIndex_le k t)
  rw [hEq] at hMid
  have hMid' : |f gt - f gs| ≤ L * ρ^k := by
    exact hMid.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ L * ρ^k))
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
