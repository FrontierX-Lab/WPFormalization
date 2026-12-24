import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.BallBorel.ClassicalRoots

/-! The original deck trace characterization is independent of the
measurable side-family and of its marked-cut applications. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CuspLabels
open WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps

theorem parabolic_iff_not_axial_of_deck (Γ : SurfaceGroup) (g : PSL2)
    (hg : g ∈ Γ.val.group) (hne : g ≠ 1) : IsParabolicPSL g ↔ ¬ IsAxial g := by
  refine ⟨parabolic_not_axial, ?_⟩
  intro hAx
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have h₁ := BallBorel.ClassicalRoots.abs_trace_ge_two Γ.val.group Γ.property.2 A hg
  have h₂ : |Matrix.trace A.val| ≤ 2 :=
    le_of_not_gt fun h => hAx ((isAxial_mk_iff A).mpr h)
  have hT := le_antisymm h₂ h₁
  have hs : (Matrix.trace A.val)^2 = 4 := by nlinarith [sq_abs (Matrix.trace A.val)]
  refine ⟨A, rfl, ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩
    apply hne
    apply (QuotientGroup.eq_one_iff A).mpr
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    simpa only [Matrix.SpecialLinearGroup.coe_mul, ← hr] using
      (Matrix.scalar_commute (n := Fin 2) r (Commute.all r) b.val).symm.eq
  · simpa only [Matrix.discr_fin_two, A.property, mul_one] using sub_eq_zero.mpr hs

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
