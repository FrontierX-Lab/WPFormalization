import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineTypeDomination.HBoundary
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Own bound on the literal pre-existing BC transition density. No equality
with an actual spine marginal is assumed here; that is a separate bridge. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.NativePrefixUniform
open Common SpineTypeDomination

theorem H_pos_valid (t : SpineType) : 0<H t.val := by
  rw [←legacy_H]
  exact WP.V5.BC.criticalH_pos _ t.property

theorem side_integral_bound (C : ℝ) (hC : 0≤C)
    (hF : ∀ a∈Icc 0 Real.pi,Fcrit a≤C) (θ b : SpineType) :
    (∫ a in Icc (max 0 (θ.val-b.val)) (Real.pi-b.val),Fcrit a)≤C*(Real.pi-θ.val) := by
  let l := max 0 (θ.val-b.val)
  let r := Real.pi-b.val
  have hl : 0≤l := le_max_left _ _
  have hr : r≤Real.pi := by dsimp [r]; linarith [b.property.1]
  have hlr : l≤r := max_le (by dsimp [r]; linarith [b.property.2])
    (by dsimp [r]; linarith [θ.property.2])
  have hsub : Icc l r ⊆ Icc (0 : ℝ) Real.pi := fun a ha => ⟨hl.trans ha.1,ha.2.trans hr⟩
  have hi : IntegrableOn Fcrit (Icc l r) := continuous_Fcrit.integrableOn_Icc
  have hiC : IntegrableOn (fun _ : ℝ => C) (Icc l r) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hh := setIntegral_mono_on hi hiC measurableSet_Icc (fun a ha => hF a (hsub ha))
  have hv : (∫ a in Icc l r,C)=(r-l)*C := by
    simp [integral_const,hlr,smul_eq_mul]
  change (∫ a in Icc l r,Fcrit a)≤C*(Real.pi-θ.val)
  rw [hv] at hh
  have hg : θ.val-b.val≤l := le_max_right _ _
  have hlen : r-l≤Real.pi-θ.val := by dsimp [r] at *; linarith
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hlen hC])

theorem spineTransitionDensity_uniform_H_bound : ∃ D : ℝ, 0<D ∧
    ∀ θ b : SpineType, spineTransitionDensity θ.val b.val≤D*H b.val := by
  obtain ⟨c,C,hc,hC,hF⟩ := Fcrit_uniform_bounds
  have hlo (t : SpineType) : c*Real.pi*(Real.pi-t.val)≤H t.val := by
    have h := H_lower_quadratic c (fun a ha => (hF a ha).1) t.val ⟨t.property.1,t.property.2.le⟩
    have hd := sub_nonneg.mpr t.property.2.le
    nlinarith [mul_nonneg hc.le (mul_nonneg t.property.1 hd)]
  refine ⟨2*C/(c*Real.pi),div_pos (by positivity) (mul_pos hc Real.pi_pos),?_⟩
  intro θ b
  have ht : 0<Real.pi-θ.val := sub_pos.mpr θ.property.2
  have hht : 0<H θ.val := lt_of_lt_of_le (mul_pos (mul_pos hc Real.pi_pos) ht) (hlo θ)
  have hhb : 0≤H b.val := (lt_of_lt_of_le
    (mul_pos (mul_pos hc Real.pi_pos) (sub_pos.mpr b.property.2)) (hlo b)).le
  have hInt := side_integral_bound C hC.le (fun a ha => (hF a ha).2) θ b
  unfold spineTransitionDensity
  apply (mul_le_mul_of_nonneg_left hInt (div_nonneg (mul_nonneg (by norm_num) hhb) hht.le)).trans
  have hfrac : (c*Real.pi)*(Real.pi-θ.val)/H θ.val≤1 :=
    (div_le_one hht).mpr (hlo θ)
  calc
    _ = (2*C/(c*Real.pi)*H b.val)*((c*Real.pi)*(Real.pi-θ.val)/H θ.val) := by
      field_simp
    _ ≤ (2*C/(c*Real.pi)*H b.val)*1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by positivity) hhb)
    _ = _ := mul_one _

end WP.V5.Brownian.BC.NativePrefixUniform
