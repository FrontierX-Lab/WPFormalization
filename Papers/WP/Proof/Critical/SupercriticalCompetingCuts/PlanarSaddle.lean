import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarCoefficients
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCompactMoment

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.External WP.RandomGeometry

/-- Uniform actual coefficient control over EVERY planar cusp allocation
and EVERY 2<=r<=g/2. The ratio premise of the elementary identity is
eliminated by the proved central lower bound and arbitrary-index point bound. -/
theorem planar_allocation_saddle_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ b < xCritical ∧ ∃ g₀ n₀ : ℕ, 4 ≤ g₀ ∧ 2 ≤ n₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ r : ℕ, 2 ≤ r → 2*r ≤ g →
      let G := g-r+1
      let N := n+2*r-2
      let x := primitiveSaddleX G N
      x ∈ Ioo (0:ℝ) xCritical ∧ x ≤ b ∧ ∀ a : ℕ, a ≤ n → 3 ≤ a+r →
        (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r)/volumeModel P g n ≤
          (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
            x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) := by
  obtain ⟨H,hH,hRatio⟩ := primitive_coefficient_ratio P
  obtain ⟨b₀,hb₀,hCompact⟩ := WP.V5.DenseM2.bounded_density_saddle_compact
    (2*(M+1)) (by positivity)
  let b : ℝ := max b₀ (xCritical/2)
  have hb : 0 < b := (by linarith [WP.Analysis.xCritical_pos_parameter] : 0 < xCritical/2).trans_le
    (le_max_right _ _)
  have hbc : b < xCritical := max_lt_iff.mpr
    ⟨hb₀.2,by linarith [WP.Analysis.xCritical_pos_parameter]⟩
  refine ⟨b,hb,hbc,2*(Nat.ceil H+2),Nat.ceil H+2,by omega,by omega,?_⟩
  intro g n hg hn hng r hr hrg
  dsimp only
  let G : ℕ := g-r+1
  let N : ℕ := n+2*r-2
  let x : ℝ := primitiveSaddleX G N
  have hG : Nat.ceil H+2 ≤ G := by dsimp [G];omega
  have hG2 : 2 ≤ G := by omega
  have hN : n ≤ N := by dsimp [N];omega
  have hn2 : 2 ≤ n := by omega
  have hNr : ((N:ℕ):ℝ)=(n:ℝ)+2*(r:ℝ)-2 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 2 ≤ n+2*r),Nat.cast_add,Nat.cast_mul]
    norm_num
  have hGr : (g:ℝ) ≤ 2*(G:ℝ) := by exact_mod_cast (show g ≤ 2*G by dsimp [G];omega)
  have hrgR : 2*(r:ℝ) ≤ (g:ℝ) := by exact_mod_cast hrg
  have hNG : (N:ℝ) ≤ (2*(M+1))*(G:ℝ) := by
    rw [hNr]
    nlinarith [mul_le_mul_of_nonneg_left hGr (show 0 ≤ M+1 by positivity)]
  have hSize : H ≤ min (2*(G:ℝ)-1) ((N-1:ℕ):ℝ) := by
    have hc := Nat.le_ceil H
    have hGC : (Nat.ceil H:ℝ)+2 ≤ (G:ℝ) := by exact_mod_cast hG
    have hNC : (Nat.ceil H:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast (show Nat.ceil H ≤ N-1 by omega)
    exact le_min (by linarith) (hc.trans hNC)
  have hR := hRatio G N (by omega) hSize
  have hx : x ∈ Ioo (0:ℝ) xCritical := hR.1
  refine ⟨hx,(hCompact G N hG2 (by omega) hNG).2.trans (le_max_left _ _),?_⟩
  intro a ha hst
  have hshift : a+r-2 ≤ N-1 := by dsimp [N];omega
  have hindex : N-1-(a+r-2)=n-a+r-1 := by dsimp [N];omega
  have hCoeff := hR.2.2 (a+r-2) hshift
  rw [hindex] at hCoeff
  have hAlloc := planar_cusp_allocation_le P G n a r (by omega) hn2 ha hr hst x hx.1.le hCoeff
  have hContraction : volumeModel P G N ≤ volumeModel P g n := by
    have ht := iterated_volume_contraction P g n (r-1) hn2 (by omega)
    simpa only [show g-(r-1)=G by dsimp [G];omega,
      show n+2*(r-1)=N by dsimp [N];omega] using ht
  have hV : 0 < volumeModel P G N :=
    diagonal_volume_pos_nonempty P G N (by omega) (by unfold Stable;omega)
  have hNumer : 0 ≤ (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r) := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)))
      (volumeModel_nonneg_nonempty P G (n-a+r) (by omega))
  exact (div_le_div_of_nonneg_left hNumer hV hContraction).trans hAlloc

end WP.V5.CompetingCuts
