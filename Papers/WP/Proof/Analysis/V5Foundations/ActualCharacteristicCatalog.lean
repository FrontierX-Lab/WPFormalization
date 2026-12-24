import Papers.WP.Proof.Analysis.KernelRoucheZeros
/-! One actual positive root catalog with both its printed sine slots and
proved exhaustive/simple status. The same witnesses are used in every clause. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicZerosProof
open Set WP.Analysis

lemma actual_characteristic_catalog (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    ∃ u : ℕ → ℝ, StrictMono u ∧ (∀ j : ℕ,0<u j) ∧
      (∀ j : ℕ,u j<((j:ℝ)+3/2)*Real.pi) ∧
      (∀ j : ℕ,j≠0 → ((j:ℝ)+1/2)*Real.pi<u j) ∧
      (∀ j : ℕ,K Y (((u j^2-4*Y)/2:ℝ):ℂ)=0) ∧
      (∀ t : ℝ,0<t → K Y (((t^2-4*Y)/2:ℝ):ℂ)=0 → ∃ j,t=u j) ∧
      (∀ j : ℕ,deriv (deformedSine Y) (u j:ℂ)≠0) := by
  obtain ⟨u,hm,hp,hu,hl,hz⟩ := deformed_positive_roots Y hY
  refine ⟨u,hm,hp,hu,hl,hz,?_,?_⟩
  · intro t ht htz
    obtain ⟨N,hN,htN,_⟩ := large_sine_disk ‖(t:ℂ)‖ 0
    have hc := deformedSine_finite_catalog Y hY u hm hp hu hz N hN
    have htC : deformedSine Y (t:ℂ)=0 := by rw [deformedSine_ofReal];exact htz
    obtain ⟨i,hi⟩ := hc.2.2 (t:ℂ) htN htC
    cases i with
    | inl j =>
      change (t:ℂ)=(u j.val:ℂ) at hi
      exact ⟨j.val,Complex.ofReal_injective hi⟩
    | inr j =>
      change (t:ℂ)= -(u j.val:ℂ) at hi
      have he := congrArg Complex.re hi
      simp only [Complex.ofReal_re,Complex.neg_re] at he
      nlinarith [hp j.val]
  · intro j
    obtain ⟨N,hN,_,hj⟩ := large_sine_disk ‖(u j:ℂ)‖ j
    exact (deformedSine_finite_catalog Y hY u hm hp hu hz N hN).2.1 (Sum.inl ⟨j,hj⟩) |>.2.2

lemma slot_index_unique (u : ℕ → ℝ)
    (hu : ∀ j : ℕ,u j<((j:ℝ)+3/2)*Real.pi)
    (hl : ∀ j : ℕ,j≠0 → ((j:ℝ)+1/2)*Real.pi<u j)
    (k m : ℕ) (hupper : u k<((m:ℝ)+3/2)*Real.pi)
    (hlower : m=0 ∨ ((m:ℝ)+1/2)*Real.pi<u k) : k=m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkm|hmk
  · have hstep : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    rcases hlower with hm0|hm0
    · omega
    · have he : ((k:ℝ)+3/2)*Real.pi ≤ ((m:ℝ)+1/2)*Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
      exact (not_lt_of_ge (hu k).le) ((he.trans_lt hm0))
  · have hstep : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    have he : ((m:ℝ)+3/2)*Real.pi ≤ ((k:ℝ)+1/2)*Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
    exact (not_lt_of_ge hupper.le) (he.trans_lt (hl k (by omega)))

lemma root_above_branch (Y : ℝ) (hY : Y ∈ Ioo 0 y₀) (t : ℝ) (ht : 0<t)
    (hz : K Y (((t^2-4*Y)/2:ℝ):ℂ)=0) : 2*Real.sqrt Y<t := by
  by_contra hh
  have harg : (t^2-4*Y)/2 ≤ 0 := by
    have hs := Real.sq_sqrt hY.1.le
    have hs0 := Real.sqrt_nonneg Y
    nlinarith
  have hp := K_nonpositive_re_pos Y ((t^2-4*Y)/2) hY.2 harg
  rw [hz,Complex.zero_re] at hp
  exact lt_irrefl _ hp

end WP.V5.FoundationsCharacteristicZerosProof
