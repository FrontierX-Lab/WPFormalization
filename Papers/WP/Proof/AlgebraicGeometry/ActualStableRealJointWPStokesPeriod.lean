import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesSplit

/-! Boundary periods for an angular pole modulo an exact form and tangential error. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile

variable {β e : Ω} {c : ℝ} {f : ℂ → ℝ}

theorem period
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt e z ∧ ContDiffAt ℝ ∞ f z ∧
      β z = (c / (2 * π)) • angular z + fderiv ℝ f z + e z)
    (he : Tendsto (fun z => e z (Complex.I * z)) (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    ∃ ε > 0, Tendsto (fun m : ℕ => ∫ z in ball (0 : ℂ) ε,
      exterior (annulus (m + 1)) β z) atTop (𝓝 c) := by
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhdsWithin_iff.mp h
  let ε := min (r / 2) 1
  have hε : 0 < ε := lt_min (half_pos hr) one_pos
  have ht : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hu : ε ≤ 1 := min_le_right _ _
  have h' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ε) (hn : z ≠ 0) :=
    hm ⟨closedBall_subset_ball ht hz, hn⟩
  have hh := (tendsto_const_nhds (x := c)).add (error_period hε hu he)
  rw [add_zero] at hh
  exact ⟨ε, hε, hh.congr' ((split_period (β := β) (f := f) (e := e) (c := c)
    hε hu h').mono (fun _ ht => ht.symm))⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
