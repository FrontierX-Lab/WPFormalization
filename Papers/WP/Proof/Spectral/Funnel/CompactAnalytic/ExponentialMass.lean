import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.CompactCount

/-! OWN exponential mass of the ORIGINAL primitive periods. Every finite
partial sum is partitioned into genuine length bins and bounded using the
actual count supplied internally. No arbitrary length sequence is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelCompact
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real Set
open scoped NNReal

private theorem length_bin_card (s : Waist) (A : Finset (Classes.Primitive (actualFunnelGroup s)))
    (n : ℕ)
    (hf : Set.Finite {a : Classes.Primitive (actualFunnelGroup s) |
      Classes.length (actualFunnelGroup s) a ≤ (n : ℝ) + 1}) :
    (A.filter (fun a => ⌊Classes.length (actualFunnelGroup s) a⌋₊ = n)).card ≤
      Nat.card {a : Classes.Primitive (actualFunnelGroup s) //
        Classes.length (actualFunnelGroup s) a ≤ (n : ℝ) + 1} := by
  classical
  have hsub : (↑(A.filter (fun a => ⌊Classes.length (actualFunnelGroup s) a⌋₊ = n)) :
      Set (Classes.Primitive (actualFunnelGroup s))) ⊆
      {a | Classes.length (actualFunnelGroup s) a ≤ (n : ℝ) + 1} := by
    intro a ha
    have he := (Finset.mem_filter.mp ha).2
    have hl := Nat.lt_floor_add_one (Classes.length (actualFunnelGroup s) a)
    rw [he] at hl
    exact hl.le
  have hc := Set.ncard_le_ncard hsub hf
  change (A.filter (fun a => ⌊Classes.length (actualFunnelGroup s) a⌋₊ = n)).card ≤
    ({a : Classes.Primitive (actualFunnelGroup s) | Classes.length (actualFunnelGroup s) a ≤ (n : ℝ) + 1} : Set _).ncard
  simpa only [Set.ncard_coe_finset] using hc

private theorem finite_exponential_sum (s : Waist) (C a : ℝ) (hC : 0 < C) (ha : 1 < a)
    (hcount : ∀ r : ℝ, 0 < r →
      Set.Finite {p : Classes.Primitive (actualFunnelGroup s) | Classes.length (actualFunnelGroup s) p ≤ r} ∧
        (Nat.card {p : Classes.Primitive (actualFunnelGroup s) //
          Classes.length (actualFunnelGroup s) p ≤ r} : ℝ) ≤ C * exp r)
    (A : Finset (Classes.Primitive (actualFunnelGroup s))) :
    ∑ p ∈ A, exp (-a * Classes.length (actualFunnelGroup s) p) ≤
      C * exp 1 / (1 - exp (1 - a)) := by
  classical
  let bin := fun p : Classes.Primitive (actualFunnelGroup s) => ⌊Classes.length (actualFunnelGroup s) p⌋₊
  let q := exp (1 - a)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => (C * exp 1) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hbin (n : ℕ) :
      ∑ p ∈ A.filter (fun p => bin p = n), exp (-a * Classes.length (actualFunnelGroup s) p) ≤
        (C * exp 1) * q ^ n := by
    have hb := hcount ((n : ℝ) + 1) (by positivity)
    have hc := length_bin_card s A n hb.1
    have hle : (A.filter (fun p => bin p = n)).card ≤
        Nat.card {p : Classes.Primitive (actualFunnelGroup s) //
          Classes.length (actualFunnelGroup s) p ≤ (n : ℝ) + 1} := hc
    have he : ∑ p ∈ A.filter (fun p => bin p = n), exp (-a * Classes.length (actualFunnelGroup s) p) ≤
        ((A.filter (fun p => bin p = n)).card : ℝ) * exp (-a * (n : ℝ)) := by
      calc
        _ ≤ ∑ _p ∈ A.filter (fun p => bin p = n), exp (-a * (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hn := (Finset.mem_filter.mp hp).2
          have hl := Nat.floor_le (Classes.length_pos (actualFunnelGroup s) p).le
          change (bin p : ℝ) ≤ Classes.length (actualFunnelGroup s) p at hl
          rw [hn] at hl
          exact exp_le_exp.mpr (by nlinarith)
        _ = _ := by simp
    calc
      _ ≤ ((A.filter (fun p => bin p = n)).card : ℝ) * exp (-a * (n : ℝ)) := he
      _ ≤ (Nat.card {p : Classes.Primitive (actualFunnelGroup s) //
          Classes.length (actualFunnelGroup s) p ≤ (n : ℝ) + 1} : ℝ) * exp (-a * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (exp_pos _).le
      _ ≤ C * exp ((n : ℝ) + 1) * exp (-a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hb.2 (exp_pos _).le
      _ = (C * exp 1) * q ^ n := by
        dsimp [q]
        rw [← exp_nat_mul, mul_assoc, ← exp_add]
        rw [mul_assoc, ← exp_add]
        congr 1
        congr 1
        ring
  calc
    _ = ∑ n ∈ A.image bin, ∑ p ∈ A.filter (fun p => bin p = n),
        exp (-a * Classes.length (actualFunnelGroup s) p) := by
      exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem bin hp) _).symm
    _ ≤ ∑ n ∈ A.image bin, (C * exp 1) * q ^ n := Finset.sum_le_sum (fun n _ => hbin n)
    _ ≤ ∑' n : ℕ, (C * exp 1) * q ^ n := hs.sum_le_tsum _ (fun _ _ => by positivity)
    _ = C * exp 1 / (1 - exp (1 - a)) := by
      rw [(summable_geometric_of_lt_one hq0 hq1).tsum_mul_left,
        tsum_geometric_of_lt_one hq0 hq1]
      dsimp [q]
      ring

/-- Genuine ALL original primitive exponential mass, uniformly on the
whole compact waist interval. The ordinary LOCAL count is internal. -/
theorem compact_primitive_exponential_mass (S a : ℝ) (hS : 0 < S) (ha : 1 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S →
      Summable (fun p : Classes.Primitive (actualFunnelGroup s) =>
        exp (-a * Classes.length (actualFunnelGroup s) p)) ∧
      (∑' p : Classes.Primitive (actualFunnelGroup s),
        exp (-a * Classes.length (actualFunnelGroup s) p)) ≤ M := by
  obtain ⟨C, hC, hb⟩ := compact_positive_primitive_count S hS
  refine ⟨C * exp 1 / (1 - exp (1 - a)), ?_, ?_⟩
  · exact div_pos (mul_pos hC (exp_pos _)) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  · intro s hs
    have hn (p : Classes.Primitive (actualFunnelGroup s)) :
        0 ≤ exp (-a * Classes.length (actualFunnelGroup s) p) := (exp_pos _).le
    have hsum := finite_exponential_sum s C a hC ha (hb s hs)
    exact ⟨summable_of_sum_le hn hsum, Real.tsum_le_of_sum_le hn hsum⟩

end WP.V5.Spectral.FunnelCompact
