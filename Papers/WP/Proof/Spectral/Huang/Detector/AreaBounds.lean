import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
noncomputable section
namespace WP.V5.Spectral.DetectorProof
open Real

lemma surfaceArea_pos (g n : ℕ) (hg : 3 ≤ g) : 0<surfaceArea g n := by
  have hgR : (3:ℝ) ≤ g := by exact_mod_cast hg
  unfold surfaceArea
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Nat.cast_nonneg (α:=ℝ) n])

lemma truncationHeight_ge_one (L : ℝ) (Q : ℕ) (hL : 0 ≤ L) :
    1 ≤ truncationHeight L Q := by
  have he : 1 ≤ exp (L*(Q:ℝ)) := Real.one_le_exp (mul_nonneg hL (Nat.cast_nonneg _))
  unfold truncationHeight
  linarith

lemma ambient_degree_budget (g n Q : ℕ) (hg : 3 ≤ g) (hQ : 1 ≤ Q) :
    1 ≤ (g:ℝ)+(n:ℝ)*(Q:ℝ)^2 ∧ (n:ℝ)*(Q:ℝ)^2 ≤ (g:ℝ)+(n:ℝ)*(Q:ℝ)^2 ∧
    (n:ℝ) ≤ (g:ℝ)+(n:ℝ)*(Q:ℝ)^2 ∧ (g:ℝ) ≤ (g:ℝ)+(n:ℝ)*(Q:ℝ)^2 := by
  have hgR : (3:ℝ) ≤ g := by exact_mod_cast hg
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : (1:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hnp := mul_nonneg hn (sq_nonneg (Q:ℝ))
  have hnq : (n:ℝ) ≤ (n:ℝ)*(Q:ℝ)^2 := by nlinarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma removed_area_budget (g n Q : ℕ) (hg : 3 ≤ g) (hQ : 1 ≤ Q) (Y : ℝ) (hY : 1 ≤ Y) :
    |surfaceArea g n-(n:ℝ)/Y| ≤ (6*Real.pi+1)*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
  have ha := (surfaceArea_pos g n hg).le
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hY0 : 0<Y := by linarith
  have hnd : (n:ℝ)/Y ≤ n := (div_le_iff₀ hY0).mpr (by nlinarith)
  have hgb := ambient_degree_budget g n Q hg hQ
  have has : surfaceArea g n ≤ 4*Real.pi*(g:ℝ)+2*Real.pi*(n:ℝ) := by
    unfold surfaceArea
    nlinarith [Real.pi_pos]
  calc
    _ ≤ |surfaceArea g n|+|(n:ℝ)/Y| := abs_sub _ _
    _ = surfaceArea g n+(n:ℝ)/Y := by rw [abs_of_nonneg ha,abs_of_nonneg (by positivity)]
    _ ≤ 4*Real.pi*(g:ℝ)+2*Real.pi*(n:ℝ)+(n:ℝ) := by linarith
    _ ≤ 4*Real.pi*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)+
        2*Real.pi*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)+((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hgb.2.2.2 (by positivity))
        (mul_le_mul_of_nonneg_left hgb.2.2.1 (by positivity))) hgb.2.2.1
    _ = _ := by ring

end WP.V5.Spectral.DetectorProof
