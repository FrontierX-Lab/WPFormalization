import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Dictionary

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter Asymptotics WP.External WP.Task2.CoefficientsWindows WP.Coefficients
open scoped Topology

theorem bottom_ratio_gap_block_proof (P : PsiTheory) (g k : ℕ) (hg : 1≤g)
    (hk : k<3*g-2) (η : ℝ) (hη : 0<η)
    (hgap : 1+η≤bracketAdjacentRatio P g k) :
    let δ : ℝ := η/(2*(2+η))
    ∀ j : ℕ, k≤j → j<3*g-2 → (j : ℝ)≤(1+δ)*k →
      oneBoundaryRatioWeight g j/oneBoundaryRatioWeight g k ≤ 1+δ ∧
      1+η/2≤bracketAdjacentRatio P g j := by
  dsimp only
  let δ : ℝ := η/(2*(2+η))
  have hδ : 0≤δ := by dsimp [δ];positivity
  have hδ' : 0<1+δ := by linarith
  intro j hkj hj hstep
  have hw := oneBoundaryRatioWeight_pos g k hk
  have hwj := oneBoundaryRatioWeight_pos g j hj
  have hR := bracketAdjacentRatio_pos P g j hg hj
  have hfactor : 2*(j:ℝ)+3≤(1+δ)*(2*(k:ℝ)+3) := by
    nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) k)]
  have hmk : ((3*g-2-j:ℕ):ℝ)≤((3*g-2-k:ℕ):ℝ) := by
    exact_mod_cast (show 3*g-2-j≤3*g-2-k by omega)
  have hweight : oneBoundaryRatioWeight g j≤(1+δ)*oneBoundaryRatioWeight g k := by
    unfold oneBoundaryRatioWeight
    calc
      _≤(2*(j:ℝ)+3)*((3*g-2-k:ℕ):ℝ) := mul_le_mul_of_nonneg_left hmk (by positivity)
      _≤((1+δ)*(2*(k:ℝ)+3))*((3*g-2-k:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
      _=_ := by ring
  have hmono : bracketAdjacentRatio P g k*oneBoundaryRatioWeight g k≤
      bracketAdjacentRatio P g j*oneBoundaryRatioWeight g j := by
    have H := (mixedJ_ratio_monotone P g hg) hk hj hkj
    rw [bracketAdjacentRatio_eq_mixedJ P g k hg hk,bracketAdjacentRatio_eq_mixedJ P g j hg hj]
    have hek : Real.pi^2*(mixedJ P g k/mixedJ P g (k+1))/(2*oneBoundaryRatioWeight g k)*
        oneBoundaryRatioWeight g k=(Real.pi^2/2)*(mixedJ P g k/mixedJ P g (k+1)) := by
      field_simp
    have hej : Real.pi^2*(mixedJ P g j/mixedJ P g (j+1))/(2*oneBoundaryRatioWeight g j)*
        oneBoundaryRatioWeight g j=(Real.pi^2/2)*(mixedJ P g j/mixedJ P g (j+1)) := by
      field_simp
    rw [hek,hej]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  refine ⟨(div_le_iff₀ hw).mpr hweight,?_⟩
  have hfull : (1+η)*oneBoundaryRatioWeight g k≤
      bracketAdjacentRatio P g j*((1+δ)*oneBoundaryRatioWeight g k) :=
    (mul_le_mul_of_nonneg_right hgap hw.le).trans
      (hmono.trans (mul_le_mul_of_nonneg_left hweight hR.le))
  have hcancel : 1+η≤bracketAdjacentRatio P g j*(1+δ) := by
    apply (mul_le_mul_iff_left₀ hw).mp
    nlinarith only [hfull]
  have hηden : 2*(2+η)≠0 := by positivity
  have he : (1+η/2)*(1+δ)=1+3*η/4 := by dsimp [δ];field_simp;ring
  have hqq : (1+η/2)*(1+δ)≤bracketAdjacentRatio P g j*(1+δ) := by
    rw [he]
    linarith
  exact (mul_le_mul_iff_left₀ hδ').mp hqq

end WP.V5.CoefficientsVolume
