import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.NeumannEnergyTarget

/-! Zero dual energy forces membership in the kernel of the SAME positive
self-adjoint operator. The proof uses the literal supremum over its domain,
complex scalar tests and the definition of its adjoint. -/

noncomputable section

open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

private theorem quadratic_linear_term_zero (x b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 2 * t * x - t ^ 2 * b ≤ 0) : x = 0 := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have ht := h x
    rw [← hb0] at ht
    nlinarith [sq_nonneg x]
  · have ht := mul_le_mul_of_nonneg_left (h (x / b)) (sq_nonneg b)
    have heq : b ^ 2 * (2 * (x / b) * x - (x / b) ^ 2 * b) = b * x ^ 2 := by
      field_simp
      ring
    rw [heq, mul_zero] at ht
    have hx : x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ht hbpos
    nlinarith [sq_nonneg x]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def dualOperatorEnergy (A : H →ₗ.[ℂ] H) (u : H) : ℝ≥0∞ :=
  ⨆ v : A.domain,
    ENNReal.ofReal (2 * (inner ℂ u (A v)).re - (inner ℂ (v : H) (A v)).re)

omit [CompleteSpace H] in
theorem dualEnergy_zero_inner_range (A : H →ₗ.[ℂ] H)
    (hpos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re)
    (u : H) (hu : dualOperatorEnergy A u = 0) (v : A.domain) :
    inner ℂ u (A v) = 0 := by
  have htest (w : A.domain) :
      2 * (inner ℂ u (A w)).re - (inner ℂ (w : H) (A w)).re ≤ 0 := by
    have h := le_iSup (fun z : A.domain => ENNReal.ofReal
      (2 * (inner ℂ u (A z)).re - (inner ℂ (z : H) (A z)).re)) w
    change _ ≤ dualOperatorEnergy A u at h
    rw [hu] at h
    exact ENNReal.ofReal_eq_zero.mp (le_antisymm h bot_le)
  have hre (w : A.domain) : (inner ℂ u (A w)).re = 0 := by
    apply quadratic_linear_term_zero _ _ (hpos w)
    intro t
    have ht := htest ((t : ℂ) • w)
    simpa only [LinearPMap.map_smul, Submodule.coe_smul_of_tower,
      inner_smul_left, inner_smul_right, Complex.mul_re, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      mul_assoc, mul_left_comm, sq] using ht
  apply Complex.ext
  · exact hre v
  · have him := hre (Complex.I • v)
    simpa only [LinearPMap.map_smul, inner_smul_right, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.zero_im, zero_mul, one_mul,
      zero_sub, neg_eq_zero] using him

/-- No operator-domain assumption is imposed on u: it is derived from zero form energy. -/
theorem dualEnergy_zero_mem_kernel (A : H →ₗ.[ℂ] H) (hself : IsSelfAdjoint A)
    (hpos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re)
    (u : H) (hu : dualOperatorEnergy A u = 0) : u ∈ A.ker := by
  have hinner := dualEnergy_zero_inner_range A hpos u hu
  have hmem : u ∈ A.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := A) u ⟨0, by simp [hinner]⟩
  have hzero : A.adjoint ⟨u, hmem⟩ = 0 :=
    LinearPMap.adjoint_apply_eq hself.dense_domain ⟨u, hmem⟩ (by simp [hinner])
  have hk : u ∈ A.adjoint.ker := LinearPMap.mem_ker_iff.mpr ⟨⟨u, hmem⟩, rfl, hzero⟩
  rwa [LinearPMap.isSelfAdjoint_def.mp hself] at hk

theorem dualEnergy_kernel_eq_zero (A : H →ₗ.[ℂ] H) (hself : IsSelfAdjoint A)
    (hpos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re)
    (u : H) (hu : u ∈ A.ker) : dualOperatorEnergy A u = 0 := by
  obtain ⟨w, rfl, hw⟩ := LinearPMap.mem_ker_iff.mp hu
  have hsym : A.IsFormalAdjoint A := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp hself] using
      (LinearPMap.adjoint_isFormalAdjoint (T := A) hself.dense_domain)
  apply le_antisymm
  · refine iSup_le fun v => ?_
    have heq : inner ℂ (w : H) (A v) = 0 := by rw [← hsym w v, hw, inner_zero_left]
    simp only [heq, Complex.zero_re, mul_zero, zero_sub]
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hpos v)) |>.le
  · exact bot_le

theorem dualEnergy_eq_zero_iff (A : H →ₗ.[ℂ] H) (hself : IsSelfAdjoint A)
    (hpos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re) (u : H) :
    dualOperatorEnergy A u = 0 ↔ u ∈ A.ker :=
  ⟨dualEnergy_zero_mem_kernel A hself hpos u, dualEnergy_kernel_eq_zero A hself hpos u⟩

end WP.V5.Stage1.FermiCollar
