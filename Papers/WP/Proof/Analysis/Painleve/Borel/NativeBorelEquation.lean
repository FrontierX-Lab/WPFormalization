import Papers.WP.Proof.Analysis.Painleve.Borel.QuadraticBorelConvolution

noncomputable section
set_option maxHeartbeats 1000000
namespace WP.Analysis.PainleveBorel

lemma H_tail_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => (coefficient (n+1):ℂ)*p^(n+1)) (H p) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (H_hasSum hp)

lemma linearTerm_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => ((n:ℂ)/(n+1))*(coefficient (n-1):ℂ)*p^(n+1))
      (p^2*H p-weightedPrimitive p) := by
  have hmain := (H_hasSum hp).mul_left (p^2)
  have hdiff := hmain.sub (weightedPrimitive_hasSum hp)
  have hshift : HasSum
      (fun n : ℕ => (((n+1:ℕ):ℂ)/((n+1:ℕ)+1))*(coefficient ((n+1)-1):ℂ)*p^((n+1)+1))
      (p^2*H p-weightedPrimitive p) := by
    convert hdiff using 1
    funext n
    simp only [Nat.add_sub_cancel]
    push_cast
    have hn : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : n+2≠0)
    rw [show n+1+1=n+2 by omega, pow_add]
    simp only [show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
    field_simp [hn]
    ring
  simpa only [Finset.sum_range_one, Nat.cast_zero, Nat.zero_sub, coefficient_zero,
    Rat.cast_zero, zero_div, zero_mul, add_zero] using
    (hasSum_nat_add_iff (f := fun n : ℕ => ((n:ℂ)/(n+1))*
      (coefficient (n-1):ℂ)*p^(n+1)) 1).mp hshift

lemma forcingTerm_hasSum (p : ℂ) :
    HasSum (fun n : ℕ => ((if n=2 then (196/1875:ℂ) else 0))*p^(n+1))
      ((196/1875:ℂ)*p^3) := by
  convert hasSum_ite_eq 2 ((196/1875:ℂ)*p^3) using 1
  funext n
  split_ifs with hn
  · subst n; rfl
  · simp

/-- The actual native CCH equation under the standard Borel convention.
The linear primitive is `∫₀ᵖ s H(s) ds`, not the convolution `p ∗ H`. -/
theorem H_borel_equation {p : ℂ} (hp : ‖p‖ < 1) :
    (p^2-1)*H p - weightedPrimitive p -
      (1/2:ℂ)*segmentConvolution H H p - (196/1875:ℂ)*p^3 = 0 := by
  have hs := ((linearTerm_hasSum hp).sub
    ((segmentConvolution_hasSum hp).mul_left (1/2:ℂ))).sub (forcingTerm_hasSum p)
  have he : (fun n : ℕ => ((n:ℂ)/(n+1))*(coefficient (n-1):ℂ)*p^(n+1) -
      (1/2:ℂ)*((∑ j ∈ Finset.range (n+1), (coefficient j:ℂ)*(coefficient (n-j):ℂ)*
        (betaWeight n j:ℂ))*p^(n+1)) -
      ((if n=2 then (196/1875:ℂ) else 0))*p^(n+1)) =
      (fun n : ℕ => (coefficient (n+1):ℂ)*p^(n+1)) := by
    funext n
    have hr := congrArg (fun q : ℚ => (q:ℂ)) (coefficient_recursion n)
    simp only [coefficientStep] at hr
    push_cast at hr
    rw [hr]
    split_ifs <;> push_cast <;> ring
  change HasSum _ (p^2*H p-weightedPrimitive p -
    (1/2:ℂ)*segmentConvolution H H p-(196/1875:ℂ)*p^3) at hs
  rw [he] at hs
  have hv := hs.unique (H_tail_hasSum hp)
  linear_combination hv

end WP.Analysis.PainleveBorel
