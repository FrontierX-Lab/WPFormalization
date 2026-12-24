import Papers.WP.Proof.Volumes.VolumeContraction
import Papers.WP.Proof.Statements.ChainDefinitions
import Papers.WP.Proof.Marked.Positivity

/-! A genuine comparison of the numerical volumes at the same complexity,
and transfer of a planar logarithmic lower bound to every fixed genus. -/
noncomputable section
namespace WP.FixedGenus

theorem volumeModel_genus_zero_le (P : PsiTheory) (g n : ℕ) (hn : 3≤n) :
    volumeModel P 0 (n+2*g) ≤ volumeModel P g n := by
  induction g generalizing n with
  | zero => simp
  | succ g ih =>
    have hi := ih (n+2) (by omega)
    have hc := volume_cusp_contraction_proved P (g+1) n (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    rw [show n+2+2*g=n+2*(g+1) by omega] at hi
    exact hi.trans hc

theorem normalizedVolume_genus_zero_le (P : PsiTheory) (g n : ℕ) (hn : 3≤n) :
    normalizedVolume P 0 (n+2*g) ≤ normalizedVolume P g n := by
  have hi := volumeModel_genus_zero_le P g n hn
  simp only [normalizedVolume,Nat.mul_zero,Nat.zero_add,
    show n+2*g-3=2*g+n-3 by omega]
  exact div_le_div_of_nonneg_right hi (by positivity)

theorem normalizedVolume_pos_of_three_le (P : PsiTheory) (g n : ℕ) (hn : 3≤n) :
    0 < normalizedVolume P g n := by
  have hz := normalized_pos_valid_nonempty P g (List.replicate n 0)
    (by simp;omega) (by simp only [List.length_replicate];unfold Stable;omega)
    (by simp) 0 ⟨le_rfl,y₀_pos.le⟩
  rw [normalizedVolume,volumeModel_eq_scaled_normalized_zero_contraction]
  exact div_pos (mul_pos (by positivity) hz) (by positivity)

theorem log_normalizedVolume_genus_zero_le (P : PsiTheory) (g n : ℕ) (hn : 3≤n) :
    Real.log (normalizedVolume P 0 (n+2*g)) ≤ Real.log (normalizedVolume P g n) :=
  Real.log_le_log (normalizedVolume_pos_of_three_le P 0 (n+2*g) (by omega))
    (normalizedVolume_genus_zero_le P g n hn)

/-- The planar input is a strictly weaker theorem still to be supplied by
analytic coefficient estimates, not a replacement for the fixed-genus goal.
The genus transfer uses the actual volumes and their actual positivity. -/
theorem normalizedVolume_logarithm_lower_of_genus_zero (P : PsiTheory) (g : ℕ)
    (ell : ℝ)
    (hzero : ∃ C : ℝ, 0<C ∧ ∃N : ℕ, ∀n≥N, Stable 0 n →
      -C*Real.log ((n:ℝ)+1) ≤ Real.log (normalizedVolume P 0 n)+(n:ℝ)*ell) :
    ∃ C : ℝ, 0<C ∧ ∃N : ℕ, ∀n≥N, Stable g n →
      -C*Real.log ((n:ℝ)+1) ≤ Real.log (normalizedVolume P g n)+(n:ℝ)*ell := by
  obtain ⟨C,hC,N,hN⟩ := hzero
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (2*g:ℝ)*|ell|/Real.log 2
  have hA : 0≤A := div_nonneg (by positivity) hlog2.le
  refine ⟨2*C+A+1,by linarith,max N (max 3 (2*g)),?_⟩
  intro n hn _
  have hnN : N≤n := (le_max_left N _).trans hn
  have hn3 : 3≤n := (le_max_left 3 (2*g)).trans ((le_max_right N _).trans hn)
  have hng : 2*g≤n := (le_max_right 3 (2*g)).trans ((le_max_right N _).trans hn)
  have hnR : (3:ℝ)≤n := by exact_mod_cast hn3
  have hgR : (2*g:ℝ)≤n := by exact_mod_cast hng
  have hnpos : 0<(n:ℝ)+1 := by positivity
  have hlog : Real.log 2 ≤ Real.log ((n:ℝ)+1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogn : 0≤Real.log ((n:ℝ)+1) := hlog2.le.trans hlog
  have hshiftlog : Real.log ((n+2*g:ℕ)+1:ℝ) ≤ 2*Real.log ((n:ℝ)+1) := by
    have hle : Real.log ((n+2*g:ℕ)+1:ℝ) ≤ Real.log (2*((n:ℝ)+1)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    rw [Real.log_mul (by norm_num) hnpos.ne'] at hle
    linarith
  have hshift := hN (n+2*g) (by omega) (by unfold Stable;omega)
  have hmono := log_normalizedVolume_genus_zero_le P g n hn3
  have hshift' : -(2*C)*Real.log ((n:ℝ)+1) ≤
      Real.log (normalizedVolume P 0 (n+2*g)) + ((n:ℝ)+2*g)*ell := by
    have hmul := mul_le_mul_of_nonneg_left hshiftlog hC.le
    push_cast at hshift hmul
    nlinarith
  have hAl : (2*g:ℝ)*|ell| ≤ A*Real.log ((n:ℝ)+1) := by
    calc
      _ = A*Real.log 2 := by dsimp [A];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hA
  have hshiftcost : (2*g:ℝ)*ell ≤ A*Real.log ((n:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left (le_abs_self ell) (by positivity)).trans hAl
  nlinarith

end WP.FixedGenus
