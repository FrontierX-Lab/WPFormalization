import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixUniform.TransitionBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity

/-! OWN fixed-start upper domination of the actual angle transition by the
actual invariant law. Initial zero is included; no uniformity as theta->pi. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.FixedStartDomination
open Common SpineTypeDomination NativePrefixUniform SpineKernel
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot

lemma side_integral_remaining_angle_bound (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ a ∈ Icc 0 Real.pi, Fcrit a ≤ C) (θ b : SpineType) :
    (∫ a in Icc (max 0 (θ.val-b.val)) (Real.pi-b.val), Fcrit a) ≤ C*(Real.pi-b.val) := by
  let l := max 0 (θ.val-b.val)
  let r := Real.pi-b.val
  have hl : 0 ≤ l := le_max_left _ _
  have hr : r ≤ Real.pi := by dsimp [r]; linarith [b.property.1]
  have hlr : l ≤ r := max_le (by dsimp [r]; linarith [b.property.2])
    (by dsimp [r]; linarith [θ.property.2])
  have hsub : Icc l r ⊆ Icc (0 : ℝ) Real.pi := fun a ha => ⟨hl.trans ha.1,ha.2.trans hr⟩
  have hi : IntegrableOn Fcrit (Icc l r) := continuous_Fcrit.integrableOn_Icc
  have hiC : IntegrableOn (fun _ : ℝ => C) (Icc l r) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hh := setIntegral_mono_on hi hiC measurableSet_Icc (fun a ha => hF a (hsub ha))
  have hv : (∫ a in Icc l r, C)=(r-l)*C := by simp [integral_const,hlr,smul_eq_mul]
  change (∫ a in Icc l r, Fcrit a) ≤ C*r
  rw [hv] at hh
  exact hh.trans (by nlinarith [mul_nonneg hl hC])

/-- The constant precedes BOTH initial and target angle quantifiers. The
explicit factor H(theta)^-1 remains, so no endpoint-uniform claim is made. -/
theorem actual_transition_density_stationary_upper : ∃ C : ℝ, 0 < C ∧
    ∀ θ b : SpineType, spineTransitionDensity θ.val b.val ≤
      (C/H θ.val)*stationaryTypeDensity b.val := by
  obtain ⟨c,F,hc,hF,hbounds⟩ := Fcrit_uniform_bounds
  let q : ℝ := -Real.cos WP.firstJ₀Zero
  have hq : 0 < q := neg_pos.mpr actual_cos_first_zero_neg
  let C : ℝ := q*F/c
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro θ b
  have hHθ : 0 < H θ.val := H_pos_valid θ
  have hHb : 0 ≤ H b.val := (H_pos_valid b).le
  have hv : 0 ≤ Real.pi-b.val := sub_nonneg.mpr b.property.2.le
  have hFc : c ≤ Fcrit (Real.pi-b.val) :=
    (hbounds _ ⟨hv,by linarith [b.property.1]⟩).1
  have hnu : (2*c/q)*H b.val*(Real.pi-b.val) ≤ stationaryTypeDensity b.val := by
    calc
      _ = (2*H b.val*(Real.pi-b.val)/q)*c := by ring
      _ ≤ (2*H b.val*(Real.pi-b.val)/q)*Fcrit (Real.pi-b.val) :=
        mul_le_mul_of_nonneg_left hFc (by positivity)
      _ = _ := by
        unfold stationaryTypeDensity
        rw [(actual_H_hasDerivAt (Real.pi-b.val)).deriv]
        dsimp [q]
        ring
  have hi := side_integral_remaining_angle_bound F hF.le (fun a ha => (hbounds a ha).2) θ b
  have hp : spineTransitionDensity θ.val b.val ≤
      (2*H b.val/H θ.val)*(F*(Real.pi-b.val)) := by
    unfold spineTransitionDensity
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  calc
    _ ≤ (2*H b.val/H θ.val)*(F*(Real.pi-b.val)) := hp
    _ = (C/H θ.val)*((2*c/q)*H b.val*(Real.pi-b.val)) := by
      dsimp [C]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hnu (by dsimp [C]; positivity)

end WP.V5.Brownian.BC.FixedStartDomination
