import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndNoReverse

/-! Oriented geometric markings never invert the sign of a cusp that remains parabolic. -/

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

theorem forward_frame {b : PSL2} (hb : PositiveParabolicPSL b) :
    ∃ P : SL₂, π₀ (P * unipotent 1 * P⁻¹) = b := by
  obtain ⟨d,hd⟩ := isConj_iff.mp hb
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective d
  change π₀ P = d at hP
  refine ⟨P,?_⟩
  rw [map_mul,map_mul,map_inv,hP]
  exact hd

include S in
theorem no_negative_image (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (φ : Deck R.val → PSL2)
    (he : ∀ b : Deck R.val, ∀ z : ℍ, F ((b : PSL2) • z) = φ b • F z)
    (a : Deck R.val) (ha : PositiveParabolicPSL (a : PSL2)) :
    ¬ PositiveParabolicPSL (φ a)⁻¹ := by
  intro h
  obtain ⟨P,hP⟩ := forward_frame ha
  obtain ⟨Q,hQ⟩ := forward_frame h
  refine cusp_no_reverse S F hF P Q a hP ?_ ?_
  · intro b
    obtain ⟨U,hU⟩ := QuotientGroup.mk_surjective (φ b)
    refine ⟨U,fun z => ?_⟩
    rw [he,← hU]
    rfl
  intro z
  have hs (w : ℍ) : (φ a)⁻¹ • w = Q • ((1 : ℝ) +ᵥ (Q⁻¹ • w)) := by
    rw [← hQ]
    change (Q * unipotent 1 * Q⁻¹) • w = _
    rw [mul_smul,mul_smul,unipotent_smul]
  have ht := hs (φ a • F z)
  rw [inv_smul_smul] at ht
  rw [he]
  exact (show (-1 : ℝ) +ᵥ (Q⁻¹ • F z) = Q⁻¹ • (φ a • F z) by
    calc
      _ = (-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ (Q⁻¹ • (φ a • F z))) := by
        exact congrArg (fun w : ℍ => (-1 : ℝ) +ᵥ w)
          ((congrArg (fun w : ℍ => Q⁻¹ • w) ht).trans (inv_smul_smul _ _))
      _ = _ := by rw [← add_vadd,neg_add_cancel,zero_vadd]).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
