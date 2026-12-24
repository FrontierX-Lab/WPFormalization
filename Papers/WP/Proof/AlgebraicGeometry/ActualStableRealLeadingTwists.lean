import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedOrbit

/-! The actual fixed-slice orbifold factors and the primitive twist lattice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

namespace Fixed

variable {m r : ℕ} (Z : Fin m → Fixed)

abbrev labels := ∀ i, (Z i).X
abbrev groups := ∀ i, (Z i).G
abbrev targets := ∀ i, (Z i).Q
abbrev twists (r : ℕ) := (Fin r → ℝ) × labels Z
abbrev input (r : ℕ) := (volume : Measure (Fin r → ℝ)).prod
  (Measure.pi fun i => (Z i).μ)

def box (x : PositiveLengths r) :=
  (∏ i, (Z i).ν univ) * ∏ j, ENNReal.ofReal (x.val j)

theorem twist_weight (x : PositiveLengths r)
    (shift : groups Z → labels Z → Fin r → ℝ)
    (w : twists Z r → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ t y, (∑' a : groups Z, ∑' n : Fin r → ℤ,
      w (shift a y + physicalTwistPeriodVector x n + t, a • y)) = 1) :
    (∫⁻ z, w z ∂input Z r) = box Z x := by
  let pr (y : labels Z) : targets Z := fun i => (Z i).proj (y i)
  have hp : Measurable pr := measurable_pi_iff.mpr fun i =>
    (Z i).measurable_proj.comp (measurable_pi_apply i)
  choose u hu hu' using fun i => (Z i).section_exists
  let s (q : targets Z) : labels Z := fun i => u i (q i)
  have hs : Measurable s := measurable_pi_iff.mpr fun i => (hu i).comp (measurable_pi_apply i)
  have hr : RightInverse s pr := fun y => funext fun i => hu' i (y i)
  have ho (y z : labels Z) : pr y = pr z ↔ ∃ a : groups Z, a • y = z := by
    constructor
    · intro he
      choose a ha using fun i => ((Z i).orbit (y i) (z i)).mp (congrFun he i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => ((Z i).orbit _ _).mpr ⟨a i, rfl⟩
  let μ := Measure.pi (fun i => (Z i).μ)
  let ν := Measure.pi (fun i => (Z i).ν)
  have hm (a : groups Z) : MeasurePreserving (fun y : labels Z => a • y) μ μ :=
    measurePreserving_pi _ _ fun i => (Z i).preserving (a i)
  let C := measuredOrbitCharts_pi (fun i => (Z i).μ) (fun i => (Z i).ν)
    (fun i => (Z i).proj) (fun i => (Z i).measurable_proj) (fun i => (Z i).measured)
  let J (y : labels Z) := ∫⁻ t : Fin r → ℝ, w (t, y)
  have hJ : Measurable J := hw.lintegral_prod_left'
  rw [input, lintegral_prod_symm' _ hw,
    ← measuredOrbitCharts_lintegral_group_sum μ ν pr s hp hs hr ho hm C J hJ]
  have he (y : labels Z) : (∑' a : groups Z, J (a • y)) = volume (physicalTwistBox x) := by
    let U (a : groups Z) (t : Fin r → ℝ) :=
      ∑' n : Fin r → ℤ, w (shift a y + physicalTwistPeriodVector x n + t, a • y)
    have hU (a : groups Z) : Measurable (U a) := Measurable.tsum fun _ =>
      hw.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    have e (a : groups Z) : J (a • y) = ∫⁻ t in physicalTwistBox x, U a t :=
      (lintegral_physicalTwistBox_periodic_sum x (shift a y) (fun t => w (t, a • y))
        (hw.comp measurable_prodMk_right)).symm
    simp_rw [e]
    rw [← lintegral_tsum fun a => (hU a).aemeasurable]
    simp only [U, h, setLIntegral_one]
  simp only [he, lintegral_const, ν, Measure.pi_univ, box, volume_physicalTwistBox]
  exact mul_comm _ _

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
