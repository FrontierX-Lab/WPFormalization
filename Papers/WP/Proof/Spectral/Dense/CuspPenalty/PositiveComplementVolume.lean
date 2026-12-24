import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PositiveComplementDegrees
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalScale

/-! The original genus sums (R.14) bound the actual ordered volume
factors for the nonexceptional physical ranks, uniformly in r. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry WP.V5.DenseShifts WP.V5.Stage1.ShortFS3
universe u v
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

private theorem degree_genus_volume_upper :
    ∃ E K : ℝ, 0 < E ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → Stable g n → 1 ≤ n →
      ∀ h l v₀ w : ℕ, ∀ p : Fin w → ℕ, (∀ i, 1 ≤ p i) →
        1 ≤ l+2*v₀+∑ i,p i → 1 ≤ complexity h (l+2*v₀+∑ i,p i) →
        ∀ θ ∈ Icc (0:ℝ) 1,
        orderedPenaltyDegreeGenusVolume G g n h l v₀ w p θ ≤
          E*allocationGenusSum P g n h l v₀ w p θ := by
  obtain ⟨E,K,hE,hK,g₀,h⟩ := cusp_penalty_evaluation_proved P
  refine ⟨E,K,hE,hK,g₀,?_⟩
  intro g n hg hn hs hn₁ h₀ l v₀ w p hp hr hd θ hθ
  unfold orderedPenaltyDegreeGenusVolume allocationGenusSum
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hq
  · rw [actual_ordered_penalty_zero_volume_factor_eq P G g n h₀ l v₀ w p (fun i => (q i).val)
      θ hn₁ hs hr hp hq.2]
    exact h g n hg hn h₀ l v₀ w p _ (fun i => ⟨hp i,hq.1 i⟩) hd hr hq.2 θ hθ
  · simp

/-- Actual ordered genus sums satisfy the original exponent of (R.14),
with the same original physical cuff counts. -/
theorem actual_positive_complement_genus_volume_upper (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ B K : ℝ, 1 ≤ B ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → Stable g n → 1 ≤ n →
      ∀ h l v₀ w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀ i, 1 ≤ p i) →
        1 ≤ complexity h (l+2*v₀+∑ i,p i) → ∀ θ ∈ Icc (0:ℝ) 1,
        orderedPenaltyDegreeGenusVolume G g n h l v₀ w p θ ≤
          B*(n:ℝ)*parentSigma g n*B^(l+2*v₀+(∑ i,p i)+h)*
            Real.rpow (denseEpsilon g n)
              ((5/2:ℝ)*((h:ℝ)+(v₀:ℝ))+(3/2:ℝ)*(((∑ i,p i:ℕ):ℝ)-1)) := by
  obtain ⟨E,K₁,hE,hK₁,g₁,hVol⟩ := degree_genus_volume_upper (G:=G)
  obtain ⟨A,K₂,hA,hK₂,g₂,hGenus⟩ := cusp_penalty_genus_sum_proved P
  let B := max (max 1 A) (E*A)
  refine ⟨B,max 1 (max K₁ K₂),(le_max_left _ _).trans (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),max 2 (max g₁ g₂),?_⟩
  intro g n hg hn hs hn₁ h l v₀ w hw p hp hd θ hθ
  have hK12 : (max K₁ K₂)*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hn
  have hN₁ : K₁*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hK12
  have hN₂ : K₂*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hK12
  have hg' : max g₁ g₂ ≤ g := (le_max_right _ _).trans hg
  have hgg : 2 ≤ g := (le_max_left _ _).trans hg
  have hgn : g ≤ n := by
    exact_mod_cast ((by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (max K₁ K₂)) (Nat.cast_nonneg g)).trans hn) :
      (g:ℝ) ≤ n)
  have hpSum : 1 ≤ ∑ i,p i := by
    let i : Fin w := ⟨0,by omega⟩
    exact (hp i).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let r := l+2*v₀+∑ i,p i
  have hr : 1 ≤ r := by dsimp only [r];omega
  have h₁ := hVol g n ((le_max_left _ _).trans hg') hN₁ hs hn₁ h l v₀ w p hp hr hd θ hθ
  have h₂ := hGenus g n ((le_max_right _ _).trans hg') hN₂ h l v₀ w hw p hp hd θ hθ
  have hε : 0 ≤ denseEpsilon g n :=
    sub_nonneg.mpr ((div_le_one Analysis.xCritical_pos_parameter).2
      (source_saddle_spec g n hgg (hgg.trans hgn)).1.2.le)
  have hSig : 0 ≤ parentSigma g n := Real.sqrt_nonneg _
  have hExp := Real.rpow_nonneg hε ((5/2:ℝ)*((h:ℝ)+(v₀:ℝ))+(3/2:ℝ)*(((∑ i,p i:ℕ):ℝ)-1))
  apply h₁.trans ((mul_le_mul_of_nonneg_left h₂ hE.le).trans _)
  calc
    _ = (E*A)*(n:ℝ)*parentSigma g n*A^(r+h)*
          Real.rpow (denseEpsilon g n)
            ((5/2:ℝ)*((h:ℝ)+(v₀:ℝ))+(3/2:ℝ)*(((∑ i,p i:ℕ):ℝ)-1)) := by
      dsimp only [r]
      ring
    _ ≤ _ := by
      have hAB : A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      have hEB : E*A ≤ B := le_max_right _ _
      have hpB := pow_le_pow_left₀ hA.le hAB (r+h)
      gcongr

end WP.V5.DenseGeometry
