import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCorrection

/-! Either a zero or a pole can be regularized by any change confined to its inner disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {w f h Ω r g : ℂ → ℝ} {R P S : ℝ}

theorem disk_correction (hf : ContDiff ℝ ∞ f) (a : ℂ) (hR : 0 < R)
    (hP : R ≤ P) (hS : P < S)
    (positive : Bool)
    (he : ∀ z ∈ closedBall a P, w =ᶠ[𝓝 z] 1 ∧ HarmonicAt h z)
    (ha : ∀ z ∈ tsupport w, P < ‖z - a‖ → Ω z = dd f z)
    (hg : ContDiff ℝ ∞ g)
    (hK : ∀ z ∈ closedBall a P, Ω z = dd g z)
    (hU : ∀ z ∈ ball a S, P < ‖z - a‖ →
      f z = g z + (if positive then Real.log (Complex.normSq (z - a))
        else -Real.log (Complex.normSq (z - a))))
    (hr : ∀ z ∈ tsupport w, r z = if positive then
        Radial.zeroForm R (z - a) ![1, Complex.I]
      else -Radial.zeroForm R (z - a) ![1, Complex.I]) :
    Correction w f h Ω r := by
  let u := shifted R a
  have hu : ContDiff ℝ ∞ u := shifted_smooth hR a
  let t := if positive then (0 : ℂ → ℝ) - u else u
  have ht : ContDiff ℝ ∞ t := by
    unfold t
    split
    · exact contDiff_const.sub hu
    exact hu
  refine make_correction (g := g - t) (K := closedBall a P) (U := ball a S) hf
    (isCompact_closedBall _ _) isOpen_ball (closedBall_subset_ball hS)
    he ?_ (hg.sub ht) ?_ ?_
  · intro z hz hz'
    rw [mem_closedBall, dist_eq_norm,not_le] at hz'
    rw [hr z hz, Radial.zeroForm_outside hR (hP.trans_lt hz'), ha z hz hz', sub_self]
    simp
  · intro z hz
    have hh : z ∈ tsupport w := subset_closure
      (show z ∈ Function.support w from by
        rw [Function.mem_support,show w z = 1 from (he z hz).1.self_of_nhds]
        exact one_ne_zero)
    rw [hr z hh, hK z hz, sub hg ht]
    have h₀ : dd u z = -Radial.zeroForm R (z - a) ![1, Complex.I] := shifted_dd hR a z
    unfold t
    split
    · rw [sub (f := 0) contDiff_const hu,dd_zero_at,h₀]
      ring
    · rw [h₀]
      ring
  intro z hz hz'
  rw [mem_closedBall, dist_eq_norm,not_le] at hz'
  have h₀ : u z = Real.log (Complex.normSq (z - a)) := shifted_log hR a (hP.trans hz'.le)
  rw [hU z hz hz',Pi.sub_apply]
  unfold t
  split <;> simp [h₀,sub_eq_add_neg]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
