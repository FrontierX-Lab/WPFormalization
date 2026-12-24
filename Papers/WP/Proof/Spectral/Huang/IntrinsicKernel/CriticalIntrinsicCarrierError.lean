import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.IntrinsicCanonicalKernelError
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalBoundaryTails
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalRecordDomain

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Filter Finset Real
open scoped Topology

lemma intrinsic_two_costs_absorbed (c d t : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ((c*t : ℕ) : ℝ)^(c*t) + ((d*t : ℕ) : ℝ)^(d*t) ≤
      (((max c d+1)*t : ℕ) : ℝ)^((max c d+1)*t) := by
  let D := max c d
  let C := D+1
  let A : ℝ := ((C*t : ℕ) : ℝ)
  have hD : 1 ≤ D := hc.trans (le_max_left _ _)
  have hA : 2 ≤ A := by dsimp [A, C]; exact_mod_cast (show 2 ≤ (D+1)*t by nlinarith)
  have hleft := full_cost_power_mono c D t hc ht (le_max_left _ _)
  have hright := full_cost_power_mono d D t hd ht (le_max_right _ _)
  have hbase : ((D*t : ℕ) : ℝ) ≤ A := by
    dsimp [A, C]
    exact_mod_cast Nat.mul_le_mul_right t (Nat.le_succ D)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (D*t)) hbase (D*t)
  calc
    _ ≤ A^(D*t) + A^(D*t) := add_le_add (hleft.trans hpow) (hright.trans hpow)
    _ = 2*A^(D*t) := by ring
    _ ≤ A*A^(D*t) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = A^(D*t+1) := by rw [pow_succ]; ring
    _ ≤ A^(C*t) := pow_le_pow_right₀ (by linarith) (by dsimp [C]; nlinarith)

/-- Paper-specific carrier clause on the complete bounded critical envelope.
The exact source t=R+m+1 is used throughout. Canonical finite coefficients
are genuinely independent of truncation order R, including all positive n
and the n=0 endpoint; R=0 and m>R require no negative local expansion. -/
theorem critical_canonical_carrier_kernel_error {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℕ, 8 ≤ C ∧
      ∀ᶠ g : ℕ in atTop, ∀ {k : ℕ} (p : CarrierPattern k) (n h a R : ℕ),
        3 ≤ 2*h+a+k → (n+1 : ℝ) ≤ M*sqrt g →
        (intrinsicKernelOrder R h a k : ℝ) ≤ (g : ℝ)^θ →
        ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        |actualCarrierKernel G p g n h a x -
          ∑ j ∈ Icc 1 R, canonicalRetainedKernelCoefficient G p n h a j x/(g : ℝ)^j| ≤
          (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1) *
            ((C*intrinsicKernelOrder R h a k : ℕ) : ℝ)^(C*intrinsicKernelOrder R h a k) *
              (1+∑ i, x i)^(2*intrinsicKernelOrder R h a k) * exp (∑ i, x i) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := actual_canonical_kernel_intrinsic_error P G
  let θ := min (1/8) (min (1/(1024*M^2)) (1/(4*(C₀ : ℝ))))
  have hC₀R : 0 < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hquarter : θ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : θ < 1/(512*M^2) := by
    have hm2 : 0 < M^2 := sq_pos_of_pos hM
    have hh : θ ≤ 1/(1024*M^2) := (min_le_right _ _).trans (min_le_left _ _)
    apply hh.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have hθC : θ*(C₀ : ℝ) < 1/2 := by
    have hh : θ ≤ 1/(4*(C₀ : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := mul_le_mul_of_nonneg_right hh hC₀R.le
    have he : 1/(4*(C₀ : ℝ))*(C₀ : ℝ)=1/4 := by field_simp
    rw [he] at hh'
    linarith
  obtain ⟨D, hD, htail⟩ := critical_complementary_boundary_tail G M θ hM hθ hquarter hsmall
  let C := max C₀ D+1
  have hC : 8 ≤ C := by dsimp [C]; omega
  refine ⟨θ, hθ, C, hC, ?_⟩
  filter_upwards [htail, critical_record_genus_domain_nat M θ C₀ hM hθC]
    with g hg hdomain
  intro k p n h a R hst hn ht x hx
  let t := intrinsicKernelOrder R h a k
  have hd := hdomain n t hn ht
  have hd' : ((C₀*huangOrder R (carrierComplexity h a k : ℝ) : ℕ) : ℝ)^C₀ * (n+1 : ℝ) ≤ g := by
    simpa only [intrinsicKernelOrder_eq] using hd
  have hgrec := unabsorbed_reconstruction_genus C₀ R n g (carrierComplexity h a k : ℝ) hC₀ hd'
  have hN : 2*R < ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
  have hmain := hkernel p g n h a R hd hst hN x hx
  have hptail : patternBoundaryTail G p g n h a R x ≤ complementaryBoundaryTail G g n h a k R x := by
    unfold complementaryBoundaryTail
    exact single_le_sum (fun q _hq => actual_pattern_boundary_tail_nonneg G q g n h a R x hx) (mem_univ p)
  have hfulltail := hg n h a k R (carrierPattern_slots_pos p) hst hn ht x hx
  have hb := intrinsic_order_budgets R h a k hst
  have hk2 : k ≤ 2*t := by dsimp [t, intrinsicKernelOrder]; omega
  have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _hi => hx i)
  have hp := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1+∑ i, x i) hk2
  let W : ℝ := (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*(1+∑ i, x i)^(2*t)*exp (∑ i, x i)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have htail' : patternBoundaryTail G p g n h a R x ≤ W*((D*t : ℕ) : ℝ)^(D*t) := by
    apply hptail.trans (hfulltail.trans _)
    have hco : carrierOrder h a k R=t := rfl
    rw [hco]
    calc
      _ ≤ (((D*t : ℕ) : ℝ)^(D*t)/(g : ℝ)^(R+1)*(n+1 : ℝ)^(R+2))*
          (1+∑ i, x i)^(2*t)*exp (∑ i, x i) := by gcongr
      _ = _ := by dsimp [W]; ring
  apply hmain.trans
  calc
    _ ≤ W*((D*t : ℕ) : ℝ)^(D*t) + W*((C₀*t : ℕ) : ℝ)^(C₀*t) := by
      apply add_le_add htail'
      apply le_of_eq
      dsimp [W, t]
      ring
    _ = W*(((C₀*t : ℕ) : ℝ)^(C₀*t)+((D*t : ℕ) : ℝ)^(D*t)) := by ring
    _ ≤ W*((C*t : ℕ) : ℝ)^(C*t) :=
      mul_le_mul_of_nonneg_left (intrinsic_two_costs_absorbed C₀ D t (by omega) (by omega) hb.1) hW
    _ = _ := by dsimp [W, t]; ring

end WP.V5.Spectral.RetainedProof
