import Papers.WP.Proof.Geometry.ParabolicFrame
import Papers.WP.Proof.Geometry.UnipotentCentralizer

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCollar

namespace WP.Geometry.HyperbolicCusps

/-- Genuine signed normal form of EVERY integer power, including negative periods and
negative SL representatives. The existing centralizer and true horizontal-action lemmas
identify the actual parameter n*q, without a new matrix classification assumption. -/
theorem signed_inFrame_zpow_in_cusp_frame (P A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (n : ℤ) :
    inFrame P (A^n) = unipotent ((n : ℝ)*q) ∨
      inFrame P (A^n) = -unipotent ((n : ℝ)*q) := by
  have hpow : inFrame P (A^n) = (inFrame P A)^n := by
    simpa only [MulAut.conj_apply, inv_inv, inFrame] using (map_zpow (MulAut.conj P⁻¹) A n)
  have hc : Commute (inFrame P A) (inFrame P (A^n)) := by
    rw [hpow]
    exact (Commute.refl _).zpow_right n
  obtain ⟨s, hs⟩ := signed_unipotent_of_commute_signed (inFrame P A) (inFrame P (A^n))
    q hq hform hc
  have hact : ∀ z : ℍ, inFrame P (A^n) • z = ((n : ℝ)*q) +ᵥ z := by
    intro z
    rw [hpow]
    exact zpow_horizontal_action _ q (signed_unipotent_action _ q hform) n z
  have he : s = (n : ℝ)*q := horizontal_shift_unique _ s _
    (signed_unipotent_action _ s hs) hact
  simpa only [he] using hs

end WP.Geometry.HyperbolicCusps
