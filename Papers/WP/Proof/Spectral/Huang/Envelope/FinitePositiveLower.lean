import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.EnvelopeProof
open Finset Real

/-- A positive lower bound for a finite collection of positive real numbers. -/
theorem finite_positive_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i ∈ s, b ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb, hbound⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    refine ⟨min (f i) b, lt_min (hf i (mem_insert_self _ _)) hb, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hbound j hj)

/-- An eventual fixed-parameter logarithmic estimate, together with actual
positivity at every index, gives a global Gaussian lower envelope. The finite
prefix is handled by a genuine positive minimum, including index zero. -/
theorem gaussian_lower_of_logarithm (f : ℕ → ℝ) (ell : ℝ)
    (hf : ∀ n, 0 < f n)
    (hlog : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      |log (f n) + (n : ℝ) * ell| ≤ C * log ((n : ℝ) + 1)) :
    ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
      ∀ n : ℕ, b * exp (-a * (n : ℝ) * ((n : ℝ) + 1)) ≤ f n := by
  obtain ⟨C, hC, N, hN⟩ := hlog
  obtain ⟨b, hb, hprefix⟩ := finite_positive_lower (range N) f (fun n _ => hf n)
  let a := C + |ell| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨min 1 b, a, lt_min (by norm_num) hb, ha, ?_⟩
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : exp (-a * (n : ℝ) * ((n : ℝ) + 1)) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (mul_nonneg hn (by linarith : (0 : ℝ) ≤ n + 1))])
  by_cases hlarge : N ≤ n
  · have hh := (abs_le.mp (hN n hlarge)).1
    have hl : log ((n : ℝ) + 1) ≤ n := by
      simpa using log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 1)
    have hcl := mul_le_mul_of_nonneg_left hl hC.le
    have hel := mul_le_mul_of_nonneg_left (le_abs_self ell) hn
    have hlin : -a * (n : ℝ) ≤ log (f n) := by dsimp [a]; nlinarith
    have hquad : -a * (n : ℝ) * ((n : ℝ) + 1) ≤ log (f n) := by
      have hsq := mul_nonneg ha.le (sq_nonneg (n : ℝ))
      nlinarith
    calc
      _ ≤ exp (-a * (n : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_of_le_one_left (exp_pos _).le (min_le_left _ _)
      _ ≤ exp (log (f n)) := exp_le_exp.mpr hquad
      _ = f n := exp_log (hf n)
  · have hpre := hprefix n (mem_range.mpr (by omega))
    calc
      _ ≤ min 1 b := mul_le_of_le_one_right (le_of_lt (lt_min (by norm_num) hb)) he
      _ ≤ b := min_le_right _ _
      _ ≤ f n := hpre

/-- Increasing the loss constant and decreasing its positive prefactor
preserves a literal exponential lower bound. -/
theorem exponential_lower_mono {b b' a a' q : ℝ}
    (hb' : 0 ≤ b') (hbb' : b' ≤ b) (haa' : a ≤ a') (hq : 0 ≤ q) :
    b' * exp (-a' * q) ≤ b * exp (-a * q) := by
  have he : -a' * q ≤ -a * q := by nlinarith
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hb').trans
    (mul_le_mul_of_nonneg_right hbb' (exp_pos _).le)

/-- A finite set of parameter-dependent exponential lower bounds has one
common positive prefactor and loss constant. No desired bound is a field. -/
theorem finite_uniform_exponential_lower {ι : Type*} (s : Finset ι)
    (F Q : ι → ℕ → ℝ) (hQ : ∀ i ∈ s, ∀ n, 0 ≤ Q i n)
    (hF : ∀ i ∈ s, ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
      ∀ n, b * exp (-a * Q i n) ≤ F i n) :
    ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
      ∀ i ∈ s, ∀ n, b * exp (-a * Q i n) ≤ F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, by norm_num, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b₀, a₀, hb₀, ha₀, h₀⟩ := hF i (mem_insert_self _ _)
    obtain ⟨b₁, a₁, hb₁, ha₁, h₁⟩ := ih
      (fun j hj => hQ j (mem_insert_of_mem hj))
      (fun j hj => hF j (mem_insert_of_mem hj))
    have hb : 0 < min b₀ b₁ := lt_min hb₀ hb₁
    refine ⟨min b₀ b₁, max a₀ a₁, hb, ha₀.trans_le (le_max_left _ _), ?_⟩
    intro j hj n
    rcases mem_insert.mp hj with hj | hj
    · subst j
      exact (exponential_lower_mono hb.le (min_le_left _ _) (le_max_left _ _)
        (hQ i (mem_insert_self _ _) n)).trans (h₀ n)
    · exact (exponential_lower_mono hb.le (min_le_right _ _) (le_max_right _ _)
        (hQ j (mem_insert_of_mem hj) n)).trans (h₁ j hj n)

end WP.V5.Spectral.EnvelopeProof
