import Papers.WP.Proof.Analysis.Painleve.CCH.CanonicalNativeRightWatson

/-! Every original NativeSmall solution has the same complete native power
series on fixed closed right cones, with genuine termwise differentiation.
The arbitrary solution is not identified as the canonical solution. -/
noncomputable section
namespace WP.Analysis.PainleveNativeAsymptotic
open WP.Analysis.PainleveBorel WP.External.PainleveAnalytic

theorem nativeSmall_full_cone_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N : ℕ) :
    ConeDecay (N + 1) (fun z => h z - nativeTaylorPolynomial N z) := by
  have hflat := nativeSmall_difference_flat s .lower h (actualNativeSolution .lower)
    hn (actualNativeSolution_nativeSmall .lower) (N + 1)
  have hcanon := canonical_native_cone_watson N
  convert hflat.add hcanon using 1
  funext z
  ring

theorem nativeSmall_full_cone_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) :
    ConeDecay (N + 1 + j) (iteratedDeriv j (fun z => h z - nativeTaylorPolynomial N z)) :=
  (nativeSmall_full_cone_asymptotic s h hn N).iteratedDeriv
    ((nativeSmall_cone_analytic s h hn).sub (nativeTaylorPolynomial_cone_analytic N)) j

lemma ConeDecay.right_sector {m : ℕ} {f : ℂ → ℂ} (hf : ConeDecay m f)
    (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ‖f (ray φ t)‖ ≤ C * Real.rpow t (-(m : ℝ)) := by
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  let c := Real.sin ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by dsimp [c]; linarith [Real.sin_le_one ε]
  obtain ⟨C,R,hC,hR,hb⟩ := hf c hc hc1
  refine ⟨C,R,hC,hR,?_⟩
  intro t φ ht hφ
  have ht0 : 0 < t := hR.trans_le ht
  have hnorm : ‖ray φ t‖ = t := by
    rw [ray, norm_mul, Complex.norm_of_nonneg ht0.le, complexPhase_norm, mul_one]
  have hre : (ray φ t).re = t * Real.cos φ := by
    simp [ray, Complex.mul_re, Complex.exp_re]
  have hcos := cos_ge_sin_of_margin hε.le hφ
  have hcone : c * ‖ray φ t‖ ≤ (ray φ t).re := by
    rw [hnorm, hre]
    calc
      _ ≤ Real.sin ε * t := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) ht0.le
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcos ht0.le
  have hh := hb (ray φ t) (by rwa [hnorm]) hcone
  rw [hnorm] at hh
  refine hh.trans_eq ?_
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg ht0.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Full original NativeSmall quantification, every fixed Taylor order and
every derivative order, uniformly on each full closed right cone. -/
theorem nativeSmall_full_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ‖iteratedDeriv j (fun z => h z - nativeTaylorPolynomial N z) (ray φ t)‖ ≤
        C * Real.rpow t (-((N + 1 + j : ℕ) : ℝ)) :=
  (nativeSmall_full_cone_derivative_asymptotic s h hn N j).right_sector ε hε hεpi

/-- The same complete expansion, with the original actual Borel factorial
coefficients displayed explicitly rather than hidden in an interface. -/
theorem nativeSmall_full_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ‖h (ray φ t) - (∑ n ∈ Finset.range N,
        (coefficient n : ℂ) * (n.factorial : ℂ) / (ray φ t) ^ (n + 1))‖ ≤
        C * Real.rpow t (-((N + 1 : ℕ) : ℝ)) := by
  simpa only [iteratedDeriv_zero, Nat.add_zero, nativeTaylorPolynomial] using
    nativeSmall_full_derivative_asymptotic s h hn N 0 ε hε hεpi

theorem nativeSmall_full_original_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ‖iteratedDeriv j (fun z => h z - (∑ n ∈ Finset.range N,
        (coefficient n : ℂ) * (n.factorial : ℂ) / z ^ (n + 1))) (ray φ t)‖ ≤
        C * Real.rpow t (-((N + 1 + j : ℕ) : ℝ)) := by
  simpa only [nativeTaylorPolynomial] using
    nativeSmall_full_derivative_asymptotic s h hn N j ε hε hεpi

end WP.Analysis.PainleveNativeAsymptotic
