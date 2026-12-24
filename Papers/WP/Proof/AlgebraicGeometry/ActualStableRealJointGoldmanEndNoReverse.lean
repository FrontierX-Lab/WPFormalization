import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndReverse

/-! A positive cusp cannot be carried to a negative cusp by an oriented marking. -/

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
theorem cusp_no_reverse (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (P Q : SL₂) (a : Deck R.val) (ha : π₀ (P * unipotent 1 * P⁻¹) = a)
    (hD : ∀ b : Deck R.val, ∃ U : SL₂, ∀ z : ℍ, F ((b : PSL2) • z) = U • F z)
    (hr : ∀ z : ℍ, Q⁻¹ • F ((a : PSL2) • z) = (-1 : ℝ) +ᵥ (Q⁻¹ • F z)) :
    False := by
  have hp (z : ℍ) : periodChart 0 (Q⁻¹ • F ((a : PSL2) • z)) =
      planeVerticalTranslation (-1) (periodChart 0 (Q⁻¹ • F z)) := by
    rw [hr]
    let v := Q⁻¹ • F z
    have he := period_translate ((-1 : ℝ) +ᵥ v)
    rw [← add_vadd,add_neg_cancel,zero_vadd] at he
    change periodChart 0 ((-1 : ℝ) +ᵥ v) = planeVerticalTranslation _ (periodChart 0 v)
    rw [he]
    exact Complex.ext rfl (add_neg_cancel_right _ _).symm
  refine (neg_one_lt_zero.not_gt (cusp_period_positive S F hF P Q a ha 0 (-1)
    (by norm_num) hp ?_))
  intro b
  obtain ⟨U,hU⟩ := hD b
  let w := F.symm (U⁻¹ • Q • UpperHalfPlane.I)
  let c := Q⁻¹ • F w
  let T := Q⁻¹ * U * Q
  have hc : T • c = UpperHalfPlane.I := by
    simp [T,c,w,mul_smul]
  have hT (m : ℕ) : Q⁻¹ • F ((a : PSL2) ^ m • w) = (-(m : ℝ)) +ᵥ c := by
    induction m with
    | zero => simp [c]
    | succ m ih =>
      rw [pow_succ',mul_smul,hr,ih,← add_vadd,Nat.cast_succ,neg_add_rev]
  refine ⟨w,?_⟩
  filter_upwards [reverse_height T c] with m hm
  rw [hU,period_zero]
  rw [← hT,hc] at hm
  simp only [T,mul_smul,smul_inv_smul] at hm
  exact neg_nonneg.mpr (Real.log_nonpos (UpperHalfPlane.im_pos _).le hm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
