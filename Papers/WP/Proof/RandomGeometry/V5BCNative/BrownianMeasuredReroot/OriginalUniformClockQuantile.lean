import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformEmpiricalClock
import Mathlib.Algebra.Order.Floor.Semiring

/-! Uniform control of the original empirical clock using finitely many deterministic
clock probe times, with the true order ranks as a consequence. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot

private def clockMesh (m : ℕ) (i : Fin (m + 1)) : ℝ := (i.val : ℝ) / m

private theorem clockMesh_mem_unit (m : ℕ) (i : Fin (m + 1)) :
    clockMesh m i ∈ Icc (0 : ℝ) 1 := by
  have h : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  refine ⟨by unfold clockMesh; positivity, ?_⟩
  by_cases hm : m = 0
  · simp [clockMesh, hm]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    unfold clockMesh
    exact (div_le_iff₀ hm').2 (by simpa only [one_mul] using (Nat.cast_le.2 h : (i.val : ℝ) ≤ m))

private theorem clockMesh_bracket {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i j : Fin (m + 1), clockMesh m i ≤ x ∧ x ≤ clockMesh m j ∧
      clockMesh m j - clockMesh m i ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases hx.2.eq_or_lt with he | hx₁
  · subst x
    have hLast : clockMesh m (Fin.last m) = 1 := by
      simp [clockMesh, hm'.ne']
    exact ⟨Fin.last m, Fin.last m, by rw [hLast], by rw [hLast],
      by rw [sub_self]; positivity⟩
  · let a := ⌊x * (m : ℝ)⌋₊
    have hLo : (a : ℝ) ≤ x * m := Nat.floor_le (mul_nonneg hx.1 hm'.le)
    have hHi : x * (m : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmUL : x * (m : ℝ) < (m : ℝ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hx₁ hm'
    have hat : a < m := by exact_mod_cast hLo.trans_lt hmUL
    let i : Fin (m + 1) := ⟨a, hat.trans (Nat.lt_succ_self _)⟩
    let j : Fin (m + 1) := ⟨a + 1, Nat.succ_lt_succ hat⟩
    refine ⟨i, j, ?_, ?_, ?_⟩
    · exact (div_le_iff₀ hm').2 hLo
    · apply (le_div_iff₀ hm').2
      change x * (m : ℝ) ≤ ((a + 1 : ℕ) : ℝ)
      exact_mod_cast hHi.le
    · change ((a + 1 : ℕ) : ℝ) / m - (a : ℝ) / m ≤ _
      push_cast
      rw [← sub_div]
      ring_nf
      exact le_rfl

/-- The true empirical CDF of original uniforms converges uniformly on their unit clock. -/
theorem originalUniformClock_empiricalCDF_ae_uniform :
    ∀ᵐ p ∂originalUniformClockSequence, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
        |originalClockEmpiricalCDF n (prefixOriginalUniformClock n p) x - x| < ε := by
  have hAt : ∀ᵐ p ∂originalUniformClockSequence,
      ∀ (m : ℕ) (i : Fin (m + 1)),
        Tendsto (fun n : ℕ => originalClockEmpiricalCDF n (prefixOriginalUniformClock n p)
          (clockMesh m i)) atTop (𝓝 (clockMesh m i)) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    exact fun i => originalUniformClock_empiricalCDF_ae_tendsto (clockMesh_mem_unit m i)
  filter_upwards [hAt] with p h
  intro ε hε
  obtain ⟨m, hLarge⟩ := exists_nat_gt (max (1 : ℝ) (2 / ε))
  have hm' : (0 : ℝ) < m := zero_lt_one.trans ((le_max_left _ _).trans_lt hLarge)
  have hm : 0 < m := by exact_mod_cast hm'
  have hSmall : 1 / (m : ℝ) < ε / 2 := by
    have h := (div_lt_iff₀ hε).1 ((le_max_right (1 : ℝ) (2 / ε)).trans_lt hLarge)
    apply (div_lt_iff₀ hm').2
    linarith
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (m + 1),
      |originalClockEmpiricalCDF n (prefixOriginalUniformClock n p) (clockMesh m i) -
        clockMesh m i| < ε / 2 := by
    apply Filter.eventually_all.2
    intro i
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h m i) (ε / 2) (by positivity))
  filter_upwards [hAll] with n hn
  intro x hx
  obtain ⟨i, j, hi, hj, hij⟩ := clockMesh_bracket hm hx
  let f := originalClockEmpiricalCDF n (prefixOriginalUniformClock n p)
  have hMon : Monotone f := originalClockEmpiricalCDF_mono n _
  have hLow := (abs_lt.mp (hn i)).1
  have hHigh := (abs_lt.mp (hn j)).2
  have hLower : f (clockMesh m i) ≤ f x := hMon hi
  have hUpper : f x ≤ f (clockMesh m j) := hMon hj
  change |f x - x| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end WP.V5.Brownian.MeasuredReroot
