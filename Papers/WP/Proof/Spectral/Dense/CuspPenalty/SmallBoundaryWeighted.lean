import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SmallBoundaryIntegral
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SmallBoundaryRows
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusPoint
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SmallBoundary

/-! The four small-boundary rows with the actual (R.5) cusp allocation
factors and the length weights of (R.7). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
open Set
open scoped BigOperators Classical

/-- The original sum over all admissible ordered complementary genera in
one small-boundary row, before multiplying by its length factor. -/
def orderedSmallBoundaryGenusVolume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n h l w : ℕ) (p : Fin w → ℕ) (θ : ℝ) : ℝ :=
  ∑ a : Fin w → Fin (g+1),
    if (∀ i, 1 ≤ complexity (a i).val (p i)) ∧
      g+l+w=h+(∑ i,(a i).val)+(l+∑ i,p i) then
      actualOrderedPenaltyZeroVolumeFactor P G g n h l 0 w p (fun i => (a i).val) θ
    else 0

private theorem small_boundary_genus_volume_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ E K : ℝ, 0 < E ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
      Stable g n → 1 ≤ n → ∀ h l w : ℕ, ∀ p : Fin w → ℕ, (∀ i, 1 ≤ p i) →
      1 ≤ l+∑ i,p i → 1 ≤ complexity h (l+∑ i,p i) → ∀ θ ∈ Icc (0:ℝ) 1,
      orderedSmallBoundaryGenusVolume G g n h l w p θ ≤
        E*allocationGenusSum P g n h l 0 w p θ := by
  obtain ⟨E,K,hE,hK,g₀,h⟩ := cusp_penalty_evaluation_proved P
  refine ⟨E,K,hE,hK,g₀,?_⟩
  intro g n hg hn hSt hn₁ h₀ l w p hp hr hd θ hθ
  unfold orderedSmallBoundaryGenusVolume allocationGenusSum
  simp only [mul_zero,add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with ha
  · have hr' : 1 ≤ l+2*0+∑ i,p i := by simpa only [mul_zero,add_zero] using hr
    have hd' : 1 ≤ complexity h₀ (l+2*0+∑ i,p i) := by simpa only [mul_zero,add_zero] using hd
    have hEul : g+l+0+w=h₀+(∑ i,(a i).val)+(l+2*0+∑ i,p i) := by
      simpa only [mul_zero, add_zero] using ha.2
    rw [actual_ordered_penalty_zero_volume_factor_eq P G g n h₀ l 0 w p (fun i => (a i).val)
      θ hn₁ hSt hr' hp hEul]
    exact h g n hg hn h₀ l 0 w p _ (fun i => ⟨hp i,ha.1 i⟩) hd' hr' hEul θ hθ
  · simp

/-- Each of the four original ordered small-boundary rows has the genuine
zero-boundary WP allocation weights and total length contribution bounded
by (C u^2/sqrt n), uniformly in all original labels. -/
theorem actual_ordered_small_boundary_weighted_row {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ l w : ℕ, ∀ p : Fin w → ℕ,
        (∀ i, 1 ≤ p i) →
        ((l=0 ∧ (∑ i,p i)=1 ∧ w=1) ∨ (l=1 ∧ (∑ i,p i)=1 ∧ w=1) ∨
         (l=0 ∧ (∑ i,p i)=2 ∧ w=1) ∨ (l=0 ∧ (∑ i,p i)=2 ∧ w=2)) →
        ∀ u ∈ Icc (0:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1,
        (∑ h ∈ Finset.Icc 1 (if (∑ i,p i)=1 then g-1 else g-2),
          penaltyLengthFactor (l+∑ i,p i) (2*h+(l+∑ i,p i)-2) u *
            orderedSmallBoundaryGenusVolume G g n h l w p θ) ≤ C*u^2/Real.sqrt (n:ℝ) := by
  obtain ⟨E,K_E,hE,hK_E,g_E,hVolume⟩ := small_boundary_genus_volume_upper G
  obtain ⟨A,x₀,hA,hx₀,hx₀c,hPoint⟩ := GenusBridge.point_bound_exact P
  obtain ⟨B,hB,hLength⟩ := penaltyLengthFactor_upper
  obtain ⟨K_S,hK_S,hSaddle⟩ := GenusBridge.saddle_above x₀ hx₀ hx₀c
  let F := max 1 A
  let D := B^3*A
  have hF : 1 ≤ F := le_max_left _ _
  have hD : 0 < D := mul_pos (pow_pos (zero_lt_one.trans_le hB) _) hA
  obtain ⟨K_W,hK_W,hWin⟩ := ExceptionalBridge.uniform_master (1/(4*D)) (by positivity)
  obtain ⟨Q,K_Q,hQ,hK_Q,g_Q,hFinal⟩ := cusp_penalty_small_boundary_scalar_proved
  refine ⟨12*D*E*A*F^2*Q,max (max K_E K_S) (max K_W K_Q),by positivity,
    hK_E.trans_le ((le_max_left _ _).trans (le_max_left _ _)),max 2 (max g_E g_Q),?_⟩
  intro g n hg hn l w p hp rows u hu θ hθ
  have h2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hKg : ∀ k : ℝ, k ≤ max (max K_E K_S) (max K_W K_Q) → k*(g:ℝ) ≤ n :=
    fun k hk => (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg g)).trans hn
  have hKnE := hKg K_E ((le_max_left _ _).trans (le_max_left _ _))
  have hKnS := hKg K_S ((le_max_right _ _).trans (le_max_left _ _))
  have hKnW := hKg K_W ((le_max_left _ _).trans (le_max_right _ _))
  have hKnQ := hKg K_Q ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hn2,hx⟩ := hSaddle g n h2 hKnS
  obtain ⟨_,hε,hε1,hεsmall,_⟩ := hWin g n h2 hKnW
  have hSt : Stable g n := by unfold Stable; omega
  let p₀ := ∑ i,p i
  let r := l+p₀
  let H := 2*g-2
  let ε := denseEpsilon g n
  let z := D*Real.rpow ε (5/2:ℝ)
  let N := (n:ℝ)*parentSigma g n
  let T : Finset ℕ := Finset.Icc 1 (if p₀=1 then g-1 else g-2)
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hR₁ : 1 ≤ p₀ ∧ 1 ≤ w ∧ 1 ≤ r ∧ r ≤ 2 := by
    dsimp only [p₀,r]
    rcases rows with h|h|h|h <;> omega
  have hz0 : 0 ≤ z := mul_nonneg hD.le (Real.rpow_nonneg hε.le _)
  have hz : z ≤ 1/4 := by
    have hPow : Real.rpow ε (5/2:ℝ) ≤ ε := by
      change ε^(5/2:ℝ) ≤ ε
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1:ℝ) ≤ 5/2)
    have hh := mul_le_mul_of_nonneg_left (hPow.trans hεsmall) hD.le
    exact hh.trans_eq (by field_simp)
  have hterm (h : ℕ) (hh : h ∈ T) :
      penaltyLengthFactor r (2*h+r-2) u * orderedSmallBoundaryGenusVolume G g n h l w p θ ≤
        E*A*F^2*N*u^2*(z^h*cuspPenaltyFactorialRatio l (2*h+p₀) H w) := by
    have hh₀ : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hc : 1 ≤ complexity h r := by unfold complexity; omega
    have hr : 1 ≤ l+∑ i,p i := hR₁.2.2.1
    have hpoint := hPoint g n h2 hx h l 0 w hR₁.2.1 p hp
      (by simpa only [mul_zero,add_zero] using hc) θ hθ
    simp only [mul_zero,add_zero,Nat.cast_zero] at hpoint
    have hvol := hVolume g n ((le_max_left _ _).trans ((le_max_right _ _).trans hg)) hKnE
      hSt (by omega) h l w p hp hr hc θ hθ
    have hα : (5/2:ℝ)*(h:ℝ) ≤ (5/2:ℝ)*(h:ℝ)+(3/2:ℝ)*((p₀:ℝ)-1) := by
      have hpc : (1:ℝ) ≤ p₀ := by exact_mod_cast hR₁.1
      linarith
    have hεbd : Real.rpow ε ((5/2:ℝ)*(h:ℝ)+(3/2:ℝ)*((p₀:ℝ)-1)) ≤ Real.rpow ε ((5/2:ℝ)*(h:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 hα
    have hRatio : 0 ≤ cuspPenaltyFactorialRatio l (2*h+p₀) H w := by
      unfold cuspPenaltyFactorialRatio
      positivity
    have hF0 : 0 ≤ F := zero_le_one.trans hF
    have hAC : A^r ≤ F^2 :=
      (pow_le_pow_left₀ hA.le (le_max_right _ _) r).trans (pow_le_pow_right₀ hF hR₁.2.2.2)
    have hu0 : 0 ≤ u := hu.1
    have hlen := hLength h r (2*h+r-2) (by omega) u hu
    have hlen1 : penaltyLengthFactor r (2*h+r-2) u ≤ (B^3)^h*u^2 := by
      apply hlen.trans
      have hu2 : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu.2 2
      apply mul_le_mul _ _ (pow_nonneg (sq_nonneg _) _) (pow_nonneg (pow_nonneg (zero_le_one.trans hB) _) _)
      · rw [←pow_mul]
        exact pow_le_pow_right₀ hB (by omega)
      · simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg u) hu2 hR₁.2.2.1
    have hExp₀ : 0 ≤ Real.rpow ε ((5/2:ℝ)*(h:ℝ)+(3/2:ℝ)*((p₀:ℝ)-1)) := Real.rpow_nonneg hε.le _
    have hstep : orderedSmallBoundaryGenusVolume G g n h l w p θ ≤
        E*A*N*F^2*A^h*Real.rpow ε ((5/2:ℝ)*(h:ℝ))*cuspPenaltyFactorialRatio l (2*h+p₀) H w := by
      apply hvol.trans
      have hp' := mul_le_mul_of_nonneg_left hpoint hE.le
      change E*allocationGenusSum P g n h l 0 w p θ ≤
        E*(A*(n:ℝ)*parentSigma g n*A^(r+h)*Real.rpow ε
          ((5/2:ℝ)*(h:ℝ)+(3/2:ℝ)*((p₀:ℝ)-1))*cuspPenaltyFactorialRatio l (2*h+p₀) H w) at hp'
      refine hp'.trans ?_
      rw [pow_add]
      calc
        _ = E*A*N*A^r*A^h*Real.rpow ε ((5/2:ℝ)*(h:ℝ)+(3/2:ℝ)*((p₀:ℝ)-1)) *
              cuspPenaltyFactorialRatio l (2*h+p₀) H w := by dsimp only [N]; ring
        _ ≤ _ := by gcongr
    have hRight : 0 ≤ E*A*N*F^2*A^h*Real.rpow ε ((5/2:ℝ)*(h:ℝ))*cuspPenaltyFactorialRatio l (2*h+p₀) H w :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE.le hA.le) hN)
        (sq_nonneg _)) (pow_nonneg hA.le _)) (Real.rpow_nonneg hε.le _)) hRatio
    calc
      _ ≤ penaltyLengthFactor r (2*h+r-2) u *
          (E*A*N*F^2*A^h*Real.rpow ε ((5/2:ℝ)*(h:ℝ))*cuspPenaltyFactorialRatio l (2*h+p₀) H w) :=
        mul_le_mul_of_nonneg_left hstep (by unfold penaltyLengthFactor; positivity)
      _ ≤ ((B^3)^h*u^2)*
          (E*A*N*F^2*A^h*Real.rpow ε ((5/2:ℝ)*(h:ℝ))*cuspPenaltyFactorialRatio l (2*h+p₀) H w) :=
        mul_le_mul_of_nonneg_right hlen1 hRight
      _ = _ := by
        have hpw : Real.rpow ε ((5/2:ℝ)*(h:ℝ)) = (Real.rpow ε (5/2:ℝ))^h :=
          Real.rpow_mul_natCast hε.le _ _
        rw [hpw]
        dsimp only [z,D]
        rw [mul_pow,mul_pow]
        ring
  have hRows : (∑ h ∈ T, z^h*cuspPenaltyFactorialRatio l (2*h+p₀) H w) ≤
      12*z/(2*(g:ℝ)-2)^2 := by
    have hH : H=2*(g-1) := by dsimp [H]; omega
    have hcast : ((g-1:ℕ):ℝ)=(g:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hbase := cusp_penalty_small_boundary_weighted_rows (g-1) (by omega) z hz0 hz
    have ht : g-1-1 = g-2 := by omega
    have he : 2*((g-1:ℕ):ℝ) = 2*(g:ℝ)-2 := by rw [hcast]; ring
    simp only [ht,he] at hbase
    dsimp only [T]
    rw [hH]
    change (l=0 ∧ p₀=1 ∧ w=1) ∨ (l=1 ∧ p₀=1 ∧ w=1) ∨
      (l=0 ∧ p₀=2 ∧ w=1) ∨ (l=0 ∧ p₀=2 ∧ w=2) at rows
    rcases rows with ⟨hl,hp₀,hw⟩|⟨hl,hp₀,hw⟩|⟨hl,hp₀,hw⟩|⟨hl,hp₀,hw⟩
    · simpa [hl,hp₀,hw] using hbase.1
    · simpa [hl,hp₀,hw] using hbase.2.1
    · simpa [hl,hp₀,hw] using hbase.2.2.1
    · simpa [hl,hp₀,hw] using hbase.2.2.2
  have hq := hFinal g n ((le_max_right _ _).trans ((le_max_right _ _).trans hg)) hKnQ u hu.1
  change (∑ h ∈ T, penaltyLengthFactor r (2*h+r-2) u * orderedSmallBoundaryGenusVolume G g n h l w p θ) ≤ _
  calc
    _ ≤ E*A*F^2*N*u^2*(∑ h ∈ T, z^h*cuspPenaltyFactorialRatio l (2*h+p₀) H w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ ≤ E*A*F^2*N*u^2*(12*z/(2*(g:ℝ)-2)^2) := mul_le_mul_of_nonneg_left hRows (by positivity)
    _ = (12*D*E*A*F^2)*(N*Real.rpow ε (5/2:ℝ)*u^2/(2*(g:ℝ)-2)^2) := by dsimp only [z]; ring
    _ ≤ _ := by
      change N*Real.rpow ε (5/2:ℝ)*u^2/(2*(g:ℝ)-2)^2 ≤ Q*u^2/Real.sqrt (n:ℝ) at hq
      exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 12*D*E*A*F^2)).trans_eq (by ring)

end WP.V5.DenseGeometry
