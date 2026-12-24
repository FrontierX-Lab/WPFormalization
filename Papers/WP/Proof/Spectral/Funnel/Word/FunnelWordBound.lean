import Papers.WP.Proof.Spectral.Funnel.Word.FunnelWordEigenLength
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelWordProof
open Set Real WP.V5.Task2.CriticalMoving
open scoped MatrixGroups

lemma integer_absolute_lower_bound (m : ℤ) (hm : m≠0) : 1≤|(m:ℝ)| := by
  by_cases h : 0 ≤ m
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    have hh : (1:ℤ) ≤ m := by omega
    exact_mod_cast hh
  · have hh : (1:ℤ)≤ -m := by omega
    rw [abs_of_neg (by exact_mod_cast (show m<0 by omega))]
    exact_mod_cast hh

/-- Full source word estimate, on the literal integer powers of the actual
parabolic generators and their true Poincare displacement infimum. -/
theorem funnel_word_proved (s : ℝ) (hs : 0<s) (q : ℕ) (hq : 1≤q)
    (m n : Fin q→ℤ) (hm : ∀ i,m i≠0) (hn : ∀ i,n i≠0) :
    (q:ℝ)*s+2*∑ i:Fin q,log |(m i:ℝ)*(n i:ℝ)|≤
      hyperbolicTranslationLength (alternatingWord s m n) := by
  let κ:=exp (s/4)
  have hk : 1<κ := one_lt_exp_iff.mpr (by linarith)
  have ha : κ+κ⁻¹=2*cosh (s/4) := by
    dsimp [κ]
    rw [cosh_eq,exp_neg]
    ring
  let xs : List (ℝ×ℝ):=List.ofFn (fun i:Fin q=>((m i:ℝ),(n i:ℝ)))
  have hv : ∀ p∈xs,1≤|p.1| ∧ 1≤|p.2| := by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact ⟨integer_absolute_lower_bound _ (hm i),integer_absolute_lower_bound _ (hn i)⟩
  have hlen : xs.length=q := List.length_ofFn
  have hne : xs≠[] := by intro he; have := congrArg List.length he; simp [hlen] at this; omega
  have hmat : wordMatrix κ xs=alternatingWord s m n := by
    unfold wordMatrix alternatingWord
    rw [List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    unfold blockMatrix
    rw [ha,parabolicA_zpow,parabolicB_zpow]
    change parabolicA (2*cosh (s/4)*(m i:ℝ))*parabolicB (2*cosh (s/4)*(n i:ℝ))=
      parabolicA ((m i:ℝ)*(2*cosh (s/4)))*parabolicB ((n i:ℝ)*(2*cosh (s/4)))
    rw [mul_comm (2*cosh (s/4)) (m i:ℝ),mul_comm (2*cosh (s/4)) (n i:ℝ)]
  have hb:=word_translation_lower_bound κ xs hk hv hne
  rw [hmat,hlen] at hb
  have hsum : (xs.map (fun p=>log |p.1*p.2|)).sum=
      ∑ i:Fin q,log |(m i:ℝ)*(n i:ℝ)| := by
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hsum] at hb
  have hlog : log κ=s/4 := log_exp _
  rw [hlog] at hb
  nlinarith

end WP.V5.Spectral.FunnelWordProof
