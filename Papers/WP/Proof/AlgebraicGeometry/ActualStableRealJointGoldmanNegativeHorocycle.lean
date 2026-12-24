import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical

/-! A reflection reverses the sign of the period on every deep horocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling
open Developing.Mirror

private abbrev u (r x : ℝ) := horizontal 1 (Real.exp r) (Real.exp_pos r) x

theorem period_reflected (P Q : SL(2, ℝ)) (G : ℍ ≃ₜ ℍ)
    (hG : IsotopicToIdentity (G.trans vertical)) (r r' s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ) (hC : Continuous f) (hI : Injective f)
    (hAxis : ∀ x, G (P • u r x) = Q • u r' (f x))
    (z : ℍ) (hz : r < Real.log (P⁻¹ • z).im) (hz' : r' < Real.log (Q⁻¹ • G z).im) :
    ¬∀ x, f (x + s) = f x + t := by
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (reflectingPSL (QuotientGroup.mk Q))
  have he (w : ℍ) : vertical (Q • w) = B • vertical w := by
    have h := vertical_action (QuotientGroup.mk Q) w
    rw [← hB] at h
    exact h
  have hv (w : ℍ) : (vertical w).im = w.im := by
    have h := congrArg Complex.im (vertical_val w)
    simpa using h
  have hu (x : ℝ) : vertical (u r' x) = u r' (-x) := by
    apply UpperHalfPlane.ext
    rw [vertical_val]
    apply Complex.ext <;> simp [horizontal]
  intro h
  apply actual_positive_horocycle_period_not_reversed P B (G.trans vertical) hG r r' s t hs ht
    (fun x => - f x) hC.neg (neg_injective.comp hI) _ z hz _
  · intro x
    rw [h x]
    ring
  · intro x
    rw [Homeomorph.trans_apply,hAxis,he,hu]
  rw [Homeomorph.trans_apply, show B⁻¹ • vertical (G z) = vertical (Q⁻¹ • G z) by
    apply smul_left_cancel B
    rw [smul_inv_smul, ← he, smul_inv_smul], hv]
  exact hz'

end WP.V5.Local.MarkedReference
