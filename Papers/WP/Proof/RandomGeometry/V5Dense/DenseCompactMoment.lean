import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentProperties
import Papers.WP.Proof.Analysis.ChainParameterProfile

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry
open scoped Topology

/-- Bounded cusp/genus ratio gives a genuinely subcritical compact saddle
interval; the bound precedes every g,n. The zero n=1 saddle is included. -/
theorem bounded_density_saddle_compact (M : ℝ) (hM : 0 < M) :
    ∃ b ∈ Ico (0 : ℝ) xCritical, ∀ g n : ℕ, 2 ≤ g → 1 ≤ n →
      (n : ℝ) ≤ M*(g : ℝ) → primitiveSaddleX g n ∈ Icc (0 : ℝ) b := by
  let b := XR (densityY (2*M))
  have hY := (densityY_spec (2*M) (by positivity)).1
  have hb : b ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior _ hY,XR_strictMonoOn (by exact hY.2.le) (by simp) hY.2⟩
  refine ⟨b,hb,?_⟩
  intro g n hg hn hng
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hh : 0 < 2*(g : ℝ)-1 := by linarith
  have hd : 0 ≤ 2*(((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)) := mul_nonneg (by norm_num) (div_nonneg (by positivity) hh.le)
  have hdle : 2*(((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)) ≤ 2*M := by
    rw [Nat.cast_sub hn,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply (div_le_iff₀ hh).mpr
    nlinarith
  have hYs := (densityY_spec _ hd).1
  rw [show primitiveSaddleX g n=XR (densityY (2*(((n-1 : ℕ) : ℝ)/(2*(g : ℝ)-1)))) by
    unfold primitiveSaddleX
    congr 2
    ring]
  refine ⟨XR_nonneg_interior _ hYs,?_⟩
  apply XR_strictMonoOn.monotoneOn hYs.2.le hY.2.le
  exact chain_densityY_strictMonoOn.monotoneOn hd (show (2*M) ∈ Ici (0 : ℝ) from (mul_pos (by norm_num) hM).le) hdle

/-- All original planar weights have a uniform exponential tail on each
fixed compact physical radius interval, with C,q before x and k. -/
theorem compact_type_weight_exponential (P : PsiTheory) (b : ℝ)
    (hb : b ∈ Ico (0 : ℝ) xCritical) :
    ∃ C q : ℝ, 0 < C ∧ q ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) b,
      ∀ k : ℕ, 2 ≤ k → generalPlanarTypeWeight P k x ≤ C*q^k := by
  let q := (1+b/xCritical)/2
  have hr : 0 ≤ b/xCritical := div_nonneg hb.1 critical_x_pos.le
  have hr1 : b/xCritical < 1 := (div_lt_one critical_x_pos).mpr hb.2
  have hq : q ∈ Ioo (0 : ℝ) 1 := by dsimp [q];constructor <;> linarith
  have hrq : b/xCritical ≤ q := by dsimp [q];linarith
  let A := generalPlanarTotalWeight P xCritical
  have hA : 1 ≤ A := general_planar_total_weight_one_le P xCritical ⟨critical_x_pos.le,le_rfl⟩
  refine ⟨A/q^2,q,div_pos (lt_of_lt_of_le (by norm_num) hA) (sq_pos_of_pos hq.1),hq,?_⟩
  intro x hx k hk
  have hxq : x ≤ q*xCritical := hx.2.trans ((div_le_iff₀ critical_x_pos).mp hrq)
  have hwcrit : generalPlanarTypeWeight P k xCritical ≤ A :=
    (general_planar_type_weight_summable P xCritical ⟨critical_x_pos.le,le_rfl⟩).le_tsum k
      (fun j _ => general_planar_type_weight_nonneg P j xCritical critical_x_pos.le)
  have hw : 0 ≤ primitivePlanarWeight P k := by
    have he : k=k-2+2 := by omega
    rw [he]
    exact primitive_planar_weight_nonneg P _
  have hstep : generalPlanarTypeWeight P k x ≤ generalPlanarTypeWeight P k xCritical*q^(k-2) := by
    simp only [generalPlanarTypeWeight,if_pos hk]
    have hpow := pow_le_pow_left₀ hx.1 hxq (k-2)
    have he := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw)
    rw [mul_pow] at he
    nlinarith only [he]
  apply hstep.trans
  have he := mul_le_mul_of_nonneg_right hwcrit (pow_nonneg hq.1.le (k-2))
  apply he.trans_eq
  rw [show k=k-2+2 by omega,pow_add]
  field_simp [hq.1.ne']
  simp only [Nat.add_sub_cancel]

/-- The same M2, with its literal removable endpoint, is bounded uniformly
on every compact subcritical interval. -/
theorem compact_momentTwo_bounded (P : PsiTheory) (b : ℝ)
    (hb : b ∈ Ico (0 : ℝ) xCritical) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) b, areaMoment P 2 x ≤ C := by
  have hcont : ContinuousOn (areaMoment P 2) (Icc (0 : ℝ) b) :=
    (momentTwo_continuousOn P).mono (fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max C 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro x hx
  exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)

/-- The exact inverse kernel coefficient vanishes at the critical radius. -/
theorem inverse_kernel_tendsto_zero :
    Tendsto (fun x : ℝ => a (inverseY x)) (𝓝[<] xCritical) (𝓝 0) := by
  simpa only [a_y₀_zero,Function.comp_def] using a_continuous.continuousAt.tendsto.comp inverseY_tendsto_critical_left

/-- Completes the separately initialized compact/tail declaration. -/
theorem super_compact_weight_tail_proved (P : PsiTheory) :
    (∀ M : ℝ, 0 < M → ∃ b ∈ Ico (0 : ℝ) xCritical,
      ∀ g n : ℕ, 2 ≤ g → 1 ≤ n → (n : ℝ) ≤ M*(g : ℝ) →
        primitiveSaddleX g n ∈ Icc (0 : ℝ) b) ∧
    (∀ b ∈ Ico (0 : ℝ) xCritical, ∃ C q : ℝ,
      0 < C ∧ q ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) b,
        ∀ k : ℕ, 2 ≤ k → generalPlanarTypeWeight P k x ≤ C*q^k) :=
  ⟨bounded_density_saddle_compact,compact_type_weight_exponential P⟩

#print axioms bounded_density_saddle_compact
#print axioms compact_type_weight_exponential
#print axioms compact_momentTwo_bounded
#print axioms inverse_kernel_tendsto_zero
#print axioms super_compact_weight_tail_proved
end WP.V5.DenseM2
