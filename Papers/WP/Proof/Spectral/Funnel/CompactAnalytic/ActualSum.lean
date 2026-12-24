import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.ExponentialMass
import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.RepetitionBound

/-! Actual primitive/all-positive-repetition absolute mass on every bounded
waist interval, including the integrable logarithmic pinching envelope.
The LOCAL published count is supplied internally; no desired integrability,
series or error field is present in this theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelCompact
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.WaistLog
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real Set
open scoped NNReal

theorem actual_dirichlet_compact_log_bound (S a : ℝ) (hS : 0 < S) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Waist, s.val ≤ S →
      Summable (actualDirichletTerm a s) ∧
        (∑' p : Classes.Primitive (actualFunnelGroup s) × ℕ, actualDirichletTerm a s p)
          ≤ C * (1 + |log s.val|) := by
  classical
  let b := (a + 1) / 2
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  let L := 8 / (a - b)
  have hL : 0 < L := div_pos (by norm_num) (sub_pos.mpr hba)
  let K := waistLogConstant a 1
  have hK : 0 < K := waist_log_constant_pos a 1 (by linarith)
  obtain ⟨C0, hC0, hcount⟩ := compact_positive_primitive_count S hS
  obtain ⟨M, hM, hmass⟩ := compact_primitive_exponential_mass S b hS hb1
  refine ⟨C0 * exp 1 * K + L * M, by positivity, ?_⟩
  intro s hs
  have hh := hcount s hs 1 (by norm_num)
  let F := hh.1.toFinset
  let logS := 1 + |log s.val|
  have hlogS : 1 ≤ logS := by dsimp [logS]; linarith [abs_nonneg (log s.val)]
  let short : Classes.Primitive (actualFunnelGroup s) → ℝ :=
    fun p => if p ∈ F then K * logS else 0
  have hshort : Summable short := by
    apply summable_of_ne_finset_zero (s := F)
    intro p hp
    exact ite_eq_right hp
  have hshortSum : (∑' p, short p) = (F.card : ℝ) * K * logS := by
    rw [tsum_eq_sum (s := F) (fun p hp => show short p = 0 from ite_eq_right hp)]
    calc
      _ = ∑ _p ∈ F, K * logS := Finset.sum_congr rfl (fun p hp => ite_eq_left hp)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard : (F.card : ℝ) ≤ C0 * exp 1 := by
    have he : Nat.card {p : Classes.Primitive (actualFunnelGroup s) //
        Classes.length (actualFunnelGroup s) p ≤ 1} = F.card := by
      change ({p : Classes.Primitive (actualFunnelGroup s) |
        Classes.length (actualFunnelGroup s) p ≤ 1} : Set _).ncard = hh.1.toFinset.card
      exact Set.ncard_eq_toFinset_card _ hh.1
    simpa only [he] using hh.2
  have hrow (p : Classes.Primitive (actualFunnelGroup s)) :
      Summable (fun n : ℕ => actualDirichletTerm a s (p, n)) ∧
        (∑' n : ℕ, actualDirichletTerm a s (p, n)) ≤
          (short p + L * exp (-b * Classes.length (actualFunnelGroup s) p)) := by
    let x := Classes.length (actualFunnelGroup s) p
    have hx : 0 < x := Classes.length_pos _ p
    by_cases hx1 : x ≤ 1
    · have hr := short_period_repetition_logarithmic a x (by linarith) hx hx1
      have hpF : p ∈ F := hh.1.mem_toFinset.mpr hx1
      have hxs : s.val ≤ x := actual_primitive_length_ge_waist s p
      have hlogs : |log x| ≤ |log s.val| := by
        have hl := log_le_log s.property hxs
        have hxlog : log x ≤ 0 := log_nonpos hx.le hx1
        have hslog : log s.val ≤ 0 := log_nonpos s.property.le (hxs.trans hx1)
        rw [abs_of_nonpos hxlog, abs_of_nonpos hslog]
        linarith
      refine ⟨hr.1, ?_⟩
      change (∑' n : ℕ, positiveRepetitionTerm a x n) ≤ _
      have hs0 : short p = K * logS := ite_eq_left hpF
      rw [hs0]
      have hb0 : 0 ≤ L * exp (-b * x) := by positivity
      exact (hr.2.trans (mul_le_mul_of_nonneg_left (by dsimp [logS]; linarith) hK.le)).trans
        (le_add_of_nonneg_right hb0)
    · have hr := long_period_repetition_exponential a b x hb1 hba (le_of_lt (lt_of_not_ge hx1))
      have hn : 0 ≤ short p := by dsimp [short]; split_ifs <;> positivity
      exact ⟨hr.1, hr.2.trans (le_add_of_nonneg_left hn)⟩
  have hm := (hmass s hs).1.mul_left L
  have hmajor := hshort.add hm
  have hn (p : Classes.Primitive (actualFunnelGroup s)) :
      0 ≤ ∑' n : ℕ, actualDirichletTerm a s (p, n) :=
    tsum_nonneg (fun n => positive_repetition_term_nonneg (Classes.length_pos _ p) n)
  have houter := hmajor.of_nonneg_of_le hn (fun p => (hrow p).2)
  have hall := (summable_prod_of_nonneg
    (fun p : Classes.Primitive (actualFunnelGroup s) × ℕ =>
      positive_repetition_term_nonneg (Classes.length_pos _ p.1) p.2)).2
      ⟨fun p => (hrow p).1, houter⟩
  change Summable (actualDirichletTerm a s) at hall
  refine ⟨hall, ?_⟩
  rw [hall.tsum_prod]
  calc
    _ ≤ ∑' p : Classes.Primitive (actualFunnelGroup s),
        (short p + L * exp (-b * Classes.length (actualFunnelGroup s) p)) :=
      houter.tsum_le_tsum (fun p => (hrow p).2) hmajor
    _ = (F.card : ℝ) * K * logS + L *
        ∑' p : Classes.Primitive (actualFunnelGroup s),
          exp (-b * Classes.length (actualFunnelGroup s) p) := by
      rw [hshort.tsum_add hm, hshortSum, (hmass s hs).1.tsum_mul_left]
    _ ≤ (C0 * exp 1) * K * logS + L * M := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hK.le)
          (by linarith : 0 ≤ logS)
      · exact mul_le_mul_of_nonneg_left (hmass s hs).2 hL.le
    _ ≤ (C0 * exp 1 * K + L * M) * (1 + |log s.val|) := by
      change C0 * exp 1 * K * logS + L * M ≤ (C0 * exp 1 * K + L * M) * logS
      nlinarith [mul_nonneg (mul_pos hL hM).le (sub_nonneg.mpr hlogS)]

end WP.V5.Spectral.FunnelCompact
