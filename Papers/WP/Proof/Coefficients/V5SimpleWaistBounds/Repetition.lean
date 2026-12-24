import Papers.WP.Proof.Statements.V5.CoefficientsWindows.SimpleWaistDefinitions
import Mathlib.NumberTheory.Harmonic.Bounds

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SimpleWaist
open Set Filter WP.Task2.CoefficientsWindows
open scoped Topology

lemma compact_test_bounds (H : ℝ→ℝ) (hc : Continuous H) (hs : HasCompactSupport H) :
    ∃ R M : ℝ,1 ≤ R ∧ 0<M ∧ (∀ x : ℝ,|H x| ≤ M) ∧ (∀ x : ℝ,R<x → H x=0) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R,hR,hbound⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨max 1 R,max 1 B,le_max_left _ _,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro x
    exact (hB x).trans (le_max_right 1 B)
  · intro x hx
    by_contra hn
    have ht : x∈tsupport H := subset_tsupport H (show x∈Function.support H from hn)
    have hh := hbound x ht
    rw [Real.norm_eq_abs] at hh
    have hRx : R<x := (le_max_right 1 R).trans_lt hx
    linarith [le_abs_self x]

lemma waist_summand_bound (H : ℝ→ℝ) (M L : ℝ) (hM : 0 ≤ M) (hH : ∀ x,|H x| ≤ M)
    (hL : 0<L) (m : ℕ) :
    |L*H (((m:ℝ)+1)*L)/Real.sinh (((m:ℝ)+1)*L/2)| ≤ 2*M/((m:ℝ)+1) := by
  have hm : 0<(m:ℝ)+1 := by positivity
  have ha : 0<((m:ℝ)+1)*L/2 := by positivity
  have hs : 0<Real.sinh (((m:ℝ)+1)*L/2) := Real.sinh_pos_iff.mpr ha
  have hlow : ((m:ℝ)+1)*L/2 ≤ Real.sinh (((m:ℝ)+1)*L/2) := Real.self_le_sinh_iff.mpr ha.le
  rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos hL]
  calc
    _ ≤ L*M/Real.sinh (((m:ℝ)+1)*L/2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hH _) hL.le) hs.le
    _ ≤ L*M/(((m:ℝ)+1)*L/2) := div_le_div_of_nonneg_left (mul_nonneg hL.le hM) ha hlow
    _=_ := by field_simp

lemma waist_eq_finite_sum (H : ℝ→ℝ) (R L : ℝ) (_hR : 1 ≤ R) (hL : 0<L)
    (hH : ∀ x : ℝ,R<x → H x=0) :
    simpleWaistWeight H L=∑ m∈Finset.range (⌊R/L⌋₊+1),
      L*H (((m:ℝ)+1)*L)/Real.sinh (((m:ℝ)+1)*L/2) := by
  apply tsum_eq_sum
  intro m hm
  have hmN : ⌊R/L⌋₊+1 ≤ m := by simpa only [Finset.mem_range,not_lt] using hm
  have hmR : (⌊R/L⌋₊:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hmN
  have hlt : R/L<(m:ℝ)+1 := by linarith [Nat.lt_floor_add_one (R/L)]
  have hx : R<((m:ℝ)+1)*L := (div_lt_iff₀ hL).mp hlt
  rw [hH _ hx,mul_zero,zero_div]

theorem simple_waist_logarithmic_bound_proof (H : ℝ→ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H) (hsupport : HasCompactSupport H)
    (_heven : ∀ x : ℝ,H (-x)=H x) :
    ∃ C : ℝ,0<C ∧ ∀ L∈Ioc (0:ℝ) 1,|simpleWaistWeight H L| ≤ C*(1+|Real.log L|) := by
  obtain ⟨R,M,hR,hM,hH,hzero⟩ := compact_test_bounds H hsmooth.continuous hsupport
  refine ⟨2*M*(2+|Real.log (R+1)|),by positivity,?_⟩
  intro L hL
  let N : ℕ := ⌊R/L⌋₊+1
  have hNp : 0<(N:ℝ) := by dsimp only [N];positivity
  have hNL : (N:ℝ) ≤ (R+1)/L := by
    have hh := Nat.floor_le (div_nonneg (by linarith : 0 ≤ R) hL.1.le)
    change (N:ℝ) ≤ (R+1)/L
    dsimp only [N]
    push_cast
    apply (le_div_iff₀ hL.1).mpr
    have ht := (le_div_iff₀ hL.1).mp hh
    nlinarith [hL.2]
  have hlogN : Real.log N ≤ Real.log (R+1)+|Real.log L| := by
    have hlog := Real.log_le_log hNp hNL
    rw [Real.log_div (by linarith : R+1≠0) hL.1.ne'] at hlog
    linarith [neg_le_abs (Real.log L)]
  have hsum : (∑ m∈Finset.range N,2*M/((m:ℝ)+1))=2*M*(harmonic N:ℝ) := by
    unfold harmonic
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring

  calc
    _ ≤ ∑ m∈Finset.range N,|L*H (((m:ℝ)+1)*L)/Real.sinh (((m:ℝ)+1)*L/2)| := by
      rw [waist_eq_finite_sum H R L hR hL.1 hzero]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m∈Finset.range N,2*M/((m:ℝ)+1) := Finset.sum_le_sum (fun m _ => waist_summand_bound H M L hM.le hH hL.1 m)
    _=2*M*(harmonic N:ℝ) := hsum
    _ ≤ 2*M*(1+Real.log (R+1)+|Real.log L|) := mul_le_mul_of_nonneg_left
      ((harmonic_le_one_add_log N).trans (by linarith only [hlogN])) (by positivity)
    _ ≤ 2*M*((2+|Real.log (R+1)|)*(1+|Real.log L|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*M)
      nlinarith only [le_abs_self (Real.log (R+1)),abs_nonneg (Real.log (R+1)),abs_nonneg (Real.log L),
        mul_nonneg (abs_nonneg (Real.log (R+1))) (abs_nonneg (Real.log L))]
    _ = _ := by ring

end WP.V5.CoefficientsVolume.SimpleWaist
