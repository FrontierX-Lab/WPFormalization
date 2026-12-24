import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndEscape

/-! A cusp mapping to an inward framed boundary has positive signed length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedSource
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicMargulis

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)

include S in
theorem cusp_period_positive (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (P Q : SL₂) (a : Deck R.val) (ha : π₀ (P * unipotent 1 * P⁻¹) = a)
    (r B : ℝ) (hB : B ≠ 0)
    (hPeriod : ∀ z : ℍ, periodChart r (Q⁻¹ • F ((a : PSL2) • z)) =
      planeVerticalTranslation B (periodChart r (Q⁻¹ • F z)))
    (ho : ∀ b : Deck R.val, ∃ w : ℍ, ∀ᶠ m : ℕ in atTop,
      0 ≤ (periodChart r (Q⁻¹ • F ((b : PSL2) • ((a : PSL2) ^ m • w)))).re) :
    0 < B := by
  obtain ⟨c,hc,hs⟩ := period_shore F hF P Q r B hB (fun y => by
    rw [← cusp_shift P ha]
    exact hPeriod _)
  obtain ⟨b,U,hU,hu⟩ := cusp_away S P a ha
  obtain ⟨w,hw⟩ := ho b
  have hh := orbit_height_low (P⁻¹ * U * P) (P⁻¹ • w) hu (Real.exp_pos (-c))
  obtain ⟨m,hm,hz⟩ := (hw.and hh).exists
  let z := (b : PSL2) • ((a : PSL2) ^ m • w)
  have hl : (P⁻¹ • z).im < Real.exp (-c) := by
    change (P⁻¹ • ((b : PSL2) • ((a : PSL2) ^ m • w))).im < _
    rw [← hU,show (a : PSL2) ^ m • w = P • ((m : ℝ) +ᵥ (P⁻¹ • w)) by
      rw [← cusp_power P ha,smul_inv_smul]]
    rw [mul_smul,mul_smul] at hz
    exact hz
  have hx : c < (periodChart 0 (P⁻¹ • z)).re := by
    rw [period_zero]
    exact lt_neg.mpr ((Real.log_lt_iff_lt_exp (P⁻¹ • z).im_pos).mpr hl)
  have he := hs z (hx.trans_le (le_abs_self _))
  exact pos_of_mul_pos_left (pos_of_mul_pos_left he hm) (hc.trans hx).le

include S in
theorem cusp_cuff_positive (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (P Q : SL₂) (a : Deck R.val) (ha : π₀ (P * unipotent 1 * P⁻¹) = a)
    (B : ℝ) (hB : B ≠ 0)
    (hPeriod : ∀ z : ℍ, Q⁻¹ • F ((a : PSL2) • z) =
      (⟨Real.exp B,Real.exp_pos B⟩ : {x : ℝ // 0 < x}) • (Q⁻¹ • F z))
    (w : ℍ) (ho : ∀ d : Deck R.val, 0 ≤ (Q⁻¹ • F ((d : PSL2) • w)).re) :
    0 < B := by
  refine cusp_period_positive S F hF P Q a ha 1 B hB (fun z => ?_) (fun b => ⟨w,?_⟩)
  · rw [hPeriod,period_dilate]
  filter_upwards with m
  rw [period_one]
  have ht := ho (b * a ^ m)
  rw [Subgroup.coe_mul,Subgroup.coe_pow,mul_smul] at ht
  exact div_nonneg ht (UpperHalfPlane.im_pos _).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
