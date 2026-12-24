import Papers.WP.Proof.Local.CutSlot.Lengths
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Local.CutSlot

/-- The literal full physical twist periods: one coordinate per ACTUAL edge. -/
def twistBox {k : ℕ} (p : SlotPattern k) (y : p.Edge → ℝ) : Set (p.Edge → ℝ) :=
  Set.pi Set.univ (fun e => Set.Ico 0 (y e))

lemma volume_twistBox {k : ℕ} (p : SlotPattern k) (y : p.Edge → ℝ) (hy : ∀ e, 0 ≤ y e) :
    (volume : Measure (p.Edge → ℝ)) (twistBox p y)=ENNReal.ofReal (p.twistJacobian y) := by
  rw [twistBox,Real.volume_pi_Ico]
  simp only [sub_zero]
  exact (ENNReal.ofReal_prod_of_nonneg (fun e _ => hy e)).symm

/-- Integration of an arbitrary nonnegative observable independent of the
physical twists gives exactly one product of full edge periods. -/
lemma lintegral_twist_constant {k : ℕ} (p : SlotPattern k) (y : p.Edge → ℝ)
    (hy : ∀ e, 0 ≤ y e) (F : ℝ≥0∞) :
    (∫⁻ _tau in twistBox p y, F ∂volume)=F*ENNReal.ofReal (p.twistJacobian y) := by
  rw [lintegral_const,Measure.restrict_apply_univ,volume_twistBox p y hy]

/-- The slot Jacobian equals the physical full-cut edge product, without an
additional factor from the two formal sides of a self-pair. -/
lemma lintegral_actual_twists {n r k : ℕ} (D : WP.External.MulticurveCutData n r)
    (c : Fin D.components) (lab : Fin k ≃ CarrierSide D c)
    (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c)
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (y : Fin r → ℝ) (hy : ∀ e, 0 ≤ y e) (F : ℝ≥0∞) :
    (∫⁻ _tau in twistBox (toSlotPattern D c lab hExterior)
        (fun e => y (edgeKey D c lab hExterior e)), F ∂volume)=
      F*ENNReal.ofReal (∏ e : Fin r, y e) := by
  rw [lintegral_twist_constant _ _ (fun e => hy _),twistJacobian_eq D c lab hExterior hStar]

end WP.V5.Local.CutSlot
